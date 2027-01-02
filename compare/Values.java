import java.io.BufferedReader;
import java.io.InputStreamReader;
import java.io.PrintStream;
import tla2sany.semantic.ExprNode;
import tlc2.tool.impl.FastTool;
import tlc2.value.impl.ModelValue;
import util.SimpleFilenameToStream;
import util.ToolIO;

/**
 * TLC on the assumptions of one `T.tla` after the other, each in a folder that a line of the input names. Unlike TLC,
 * it goes on after an assumption that fails, so that random_specs.py can ask about many expressions in one run.
 */
public class Values {
  public static void main(String[] args) throws Exception {
    PrintStream out = System.out;
    BufferedReader in = new BufferedReader(new InputStreamReader(System.in));
    for (String dir; (dir = in.readLine()) != null; ) {
      ask(dir, out);
      out.println("\n!!DONE");
      out.flush();
    }
  }

  static void ask(String dir, PrintStream out) {
    try {
      ToolIO.setMode(ToolIO.SYSTEM);
      ToolIO.setUserDir(dir);
      ModelValue.init();
      FastTool tool = new FastTool(dir, "T", "T", new SimpleFilenameToStream(dir));
      ExprNode[] all = tool.getAssumptions();
      for (int i = 0; i < all.length; i++) {
        try {
          tool.isValid(all[i]);
        } catch (Throwable e) {
          String why = String.valueOf(e.getMessage()).replaceAll("\\s+", " ");
          out.println("\n!!FAIL " + i + " " + why.substring(0, Math.min(300, why.length())));
        }
        out.flush();
      }
    } catch (Throwable e) {
      out.println("\n!!BROKEN " + String.valueOf(e).replaceAll("\\s+", " "));
    }
  }
}
