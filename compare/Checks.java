import java.io.BufferedReader;
import java.io.ByteArrayOutputStream;
import java.io.File;
import java.io.InputStreamReader;
import java.io.PrintStream;
import java.lang.reflect.Method;
import java.net.URL;
import java.net.URLClassLoader;
import java.nio.file.Files;
import java.nio.file.Path;

/**
 * One TLC check after the other in one JVM: a line of the input has the arguments of `tlc2.TLC`, with a tab between them, and
 * the answer is what TLC prints and then `!!DONE` with its exit code. Each has TLC's classes anew, so nothing that TLC keeps
 * in them, as its table of names, goes from one check to the next. A first argument `-translate` runs `pcal.trans` on the file
 * that the second names, and `-values` what Values.java does with the folder that it names.
 */
public class Checks {
  public static void main(String[] args) throws Exception {
    PrintStream out = System.out;
    URL[] jars = new URL[args.length + 1];
    for (int i = 0; i < args.length; i++) jars[i] = new File(args[i]).toURI().toURL();
    // Values.java is compiled with TLC, so it is loaded with TLC's classes too.
    jars[args.length] = new File(System.getProperty("java.class.path")).toURI().toURL();
    BufferedReader in = new BufferedReader(new InputStreamReader(System.in));
    for (String line; (line = in.readLine()) != null; ) {
      ByteArrayOutputStream said = new ByteArrayOutputStream();
      PrintStream to = new PrintStream(said, true, "UTF-8");
      System.setOut(to);
      System.setErr(to);
      Path meta = Files.createTempDirectory("meta");
      int code = 255;
      try (URLClassLoader own = new URLClassLoader(jars, ClassLoader.getPlatformClassLoader())) {
        Thread.currentThread().setContextClassLoader(own);
        if (line.startsWith("-values\t")) {
          Method ask = own.loadClass("Values").getDeclaredMethod("ask", String.class, PrintStream.class);
          ask.setAccessible(true);
          // As it is said, so that one that takes for ever can be told from those before it.
          System.setOut(out);
          ask.invoke(null, line.split("\t")[1], out);
          code = 0;
        } else if (line.startsWith("-translate\t")) {
          // Only as part of a tool it doesn't end the JVM when it is done. Its class is one that only its own package sees.
          Class<?> io = own.loadClass("util.ToolIO");
          io.getMethod("setMode", int.class).invoke(null, io.getField("TOOL").getInt(null));
          Method translate = own.loadClass("pcal.trans").getDeclaredMethod("runMe", String[].class);
          translate.setAccessible(true);
          code = (Integer) translate.invoke(null, (Object) new String[] {"-nocfg", line.split("\t")[1]});
          for (String what : (String[]) io.getMethod("getAllMessages").invoke(null)) to.println(what);
        } else code = check(own, (line + "\t-metadir\t" + meta).split("\t"));
      } catch (Throwable e) {
        to.println("!!BROKEN " + e + " " + e.getCause());
      }
      remove(meta.toFile());
      to.flush();
      said.writeTo(out);
      out.println("\n!!DONE " + code);
      out.flush();
    }
    // TLC leaves threads behind.
    System.exit(0);
  }

  /** What `tlc2.TLC.main` does, without its `System.exit`. */
  static int check(ClassLoader own, String[] args) throws Exception {
    Class<?> tlc = own.loadClass("tlc2.TLC");
    Object it = tlc.getDeclaredConstructor().newInstance();
    if (!(Boolean) tlc.getMethod("handleParameters", String[].class).invoke(it, (Object) args)) return 1;
    Object files = own.loadClass("util.SimpleFilenameToStream").getDeclaredConstructor().newInstance();
    tlc.getMethod("setResolver", own.loadClass("util.FilenameToStream")).invoke(it, files);
    int error = (Integer) tlc.getMethod("process").invoke(it);
    Class<?> codes = own.loadClass("tlc2.output.EC$ExitStatus");
    return (Integer) codes.getMethod("errorConstantToExitStatus", int.class).invoke(null, error);
  }

  static void remove(File f) {
    File[] in = f.listFiles();
    if (in != null) for (File g : in) remove(g);
    f.delete();
  }
}
