import java.io.BufferedReader;
import java.io.ByteArrayOutputStream;
import java.io.File;
import java.io.InputStreamReader;
import java.io.PrintStream;
import java.net.URL;
import java.net.URLClassLoader;

/**
 * For each path of a module on stdin, one line: `ok`, or the stages in which SANY found an error, as `Parse` or
 * `Semantic`; a tab; and what it says. Its argument is tla2tools.jar, whose classes are loaded anew for each module,
 * as SANY keeps what it read.
 */
public class Sany {
    public static void main(String[] args) throws Exception {
        PrintStream out = System.out;
        URL[] jar = {new File(args[0]).toURI().toURL()};
        BufferedReader in = new BufferedReader(new InputStreamReader(System.in));
        for (String path; (path = in.readLine()) != null; ) {
            ByteArrayOutputStream said = new ByteArrayOutputStream();
            PrintStream to = new PrintStream(said);
            System.setOut(to);
            System.setErr(to);
            StringBuilder stages = new StringBuilder();
            try (URLClassLoader sany = new URLClassLoader(jar, ClassLoader.getPlatformClassLoader())) {
                Class<?> spec = sany.loadClass("tla2sany.modanalyzer.SpecObj");
                Class<?> finder = sany.loadClass("util.FilenameToStream");
                Object files = sany.loadClass("util.SimpleFilenameToStream").getConstructor(String.class).newInstance(new File(path).getParent());
                Object s = spec.getConstructor(String.class, finder).newInstance(path, files);
                try {
                    sany.loadClass("tla2sany.drivers.SANY").getMethod("frontEndMain", spec, String.class, PrintStream.class).invoke(null, s, path, to);
                } catch (Throwable t) {
                    stages.append("Crash ");
                }
                for (String stage : new String[] {"Init", "Parse", "Semantic"}) {
                    Object errors = spec.getMethod("get" + stage + "Errors").invoke(s);
                    if ((Boolean) errors.getClass().getMethod("isFailure").invoke(errors)) stages.append(stage).append(' ');
                }
            }
            to.flush();
            out.println((stages.length() == 0 ? "ok" : stages.toString().trim()) + "\t" + said.toString().replaceAll("\\s+", " ").trim());
            out.flush();
        }
    }
}
