// Runs SANY's parser (tla2tools.jar's tla2sany.parser.TLAplusParser, as SANY's ParseUnit calls it) on
// each file named on stdin, one per line, in one JVM. Prints one line per file:
//   <file> TAB accept|reject TAB <SANY's first message, on one line>
// It parses only the file itself, as `tlala parse` does: no EXTENDS or INSTANCE is followed, so no
// library modules are needed and no semantic check runs.
//
//   java -cp tla2tools.jar sany/Parse.java < files.txt
import java.io.BufferedReader;
import java.io.ByteArrayOutputStream;
import java.io.FileInputStream;
import java.io.InputStream;
import java.io.InputStreamReader;
import java.io.PrintStream;
import java.nio.charset.StandardCharsets;
import tla2sany.configuration.Configuration;
import tla2sany.parser.TLAplusParser;
import tla2sany.semantic.Errors;

public class Parse {
  public static void main(String[] args) throws Exception {
    // The table of built-in operators the parser reads, as SANY's driver loads it before it parses.
    Configuration.load(new Errors());
    PrintStream out = System.out;
    PrintStream err = System.err;
    BufferedReader files = new BufferedReader(new InputStreamReader(System.in, StandardCharsets.UTF_8));
    String file;
    while ((file = files.readLine()) != null) {
      if (file.isEmpty()) continue;
      ByteArrayOutputStream said = new ByteArrayOutputStream();
      PrintStream capture = new PrintStream(said, true, StandardCharsets.UTF_8);
      System.setOut(capture);
      System.setErr(capture);
      boolean ok;
      try (InputStream in = new FileInputStream(file)) {
        ok = new TLAplusParser(in).parse();
      } catch (Throwable t) {
        capture.println(t);
        ok = false;
      } finally {
        System.setOut(out);
        System.setErr(err);
      }
      out.println(file + "\t" + (ok ? "accept" : "reject") + "\t" + first(said.toString(StandardCharsets.UTF_8)));
    }
  }

  private static String first(String said) {
    for (String line : said.split("\n")) {
      String t = line.replace('\t', ' ').strip();
      if (!t.isEmpty() && !t.startsWith("***")) return t.length() > 200 ? t.substring(0, 200) : t;
    }
    return "";
  }
}
