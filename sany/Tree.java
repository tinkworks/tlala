// Runs SANY's parser on expressions and prints the tree it makes of each, in the notation of `sx` in
// src/parser.rs's tests, which hold tlala's tree to it (sany/trees.tsv). Reads lines on stdin:
//   <expression>[TAB anything]
// with `¶` for a line break, puts each in a module as the body of `X ==`, and prints
//   <expression> TAB <tree>, or `reject` if SANY's parser rejects it
// Lines that are empty or start with `#` are printed as they are. Parentheses don't show in the tree:
// what they group does.
//
//   java -cp tla2tools.jar sany/Tree.java < sany/trees.tsv
import java.io.BufferedReader;
import java.io.ByteArrayInputStream;
import java.io.InputStreamReader;
import java.io.OutputStream;
import java.io.PrintStream;
import java.nio.charset.StandardCharsets;
import java.util.ArrayList;
import java.util.List;
import tla2sany.configuration.Configuration;
import tla2sany.parser.SyntaxTreeNode;
import tla2sany.parser.TLAplusParser;
import tla2sany.parser.TLAplusParserConstants;
import tla2sany.semantic.Errors;
import tla2sany.st.SyntaxTreeConstants;
import tla2sany.st.TreeNode;

public class Tree implements SyntaxTreeConstants {
  private static final int NAME = TLAplusParserConstants.IDENTIFIER;

  public static void main(String[] args) throws Exception {
    Configuration.load(new Errors());
    PrintStream out = new PrintStream(System.out, false, StandardCharsets.UTF_8);
    // The parser prints its messages; they aren't wanted here.
    System.setOut(new PrintStream(OutputStream.nullOutputStream()));
    BufferedReader lines = new BufferedReader(new InputStreamReader(System.in, StandardCharsets.UTF_8));
    String line;
    while ((line = lines.readLine()) != null) {
      if (line.isEmpty() || line.startsWith("#")) {
        out.print(line + "\n");
        continue;
      }
      String src = line.split("\t", 2)[0];
      out.print(src + "\t" + tree(src) + "\n");
    }
    out.flush();
  }

  private static String tree(String src) {
    String module = "---- MODULE M ----\nX ==\n" + src.replace('¶', '\n') + "\n====\n";
    TLAplusParser parser = new TLAplusParser(new ByteArrayInputStream(module.getBytes(StandardCharsets.UTF_8)));
    try {
      if (!parser.parse()) return "reject";
    } catch (Throwable t) {
      return "reject";
    }
    // Module: begin, extends, body, end; the body's first unit is `X == e`.
    return sx(last(kid(kid(parser.rootNode(), 2), 0)));
  }

  private static SyntaxTreeNode kid(TreeNode n, int i) {
    return (SyntaxTreeNode) n.heirs()[i];
  }

  private static SyntaxTreeNode last(TreeNode n) {
    return kid(n, n.heirs().length - 1);
  }

  /** The image of an operator's node, without its prefix. */
  private static String op(TreeNode n) {
    return n.heirs().length == 0 ? n.getImage() : op(last(n));
  }

  /** The heirs from `from` on that aren't tokens, each as a tree. */
  private static List<String> parts(TreeNode n, int from) {
    List<String> out = new ArrayList<>();
    for (int i = from; i < n.heirs().length; i++) {
      if (kid(n, i).getKind() >= NULL_ID) out.add(sx(kid(n, i)));
    }
    return out;
  }

  private static String list(String head, List<String> parts) {
    return "(" + head + " " + String.join(" ", parts) + ")";
  }

  private static String list(String head, TreeNode n) {
    return list(head, parts(n, 0));
  }

  /** The names and tuples of names from `from` to the token `until`. */
  private static String names(TreeNode n, int from, String until) {
    List<String> out = new ArrayList<>();
    for (int i = from; i < n.heirs().length; i++) {
      SyntaxTreeNode h = kid(n, i);
      if (h.getImage().equals(until)) break;
      if (h.isKind(N_IdentifierTuple)) out.add("<<" + names(h, 1, ">>") + ">>");
      else if (h.isKind(NAME)) out.add(h.getImage());
    }
    return String.join(" ", out);
  }

  private static String sx(SyntaxTreeNode n) {
    switch (n.getKind()) {
      case N_GeneralId: {
        if (kid(n, 0).heirs().length > 0) return "?";
        SyntaxTreeNode id = kid(n, 1);
        String name = id.getImage();
        if (!id.isKind(NAME)) return "`" + name + "`";
        return name.equals("TRUE") || name.equals("FALSE") ? name.toLowerCase() : name;
      }
      case N_GenInfixOp:
      case N_GenPostfixOp:
      case N_GenPrefixOp:
      case N_GenNonExpPrefixOp:
        return "`" + op(n) + "`";
      case N_Number:
        return kid(n, 0).getImage();
      case N_String:
        return "\"" + n.getImage().replace("\"", "") + "\"";
      case N_ParenExpr:
        return sx(kid(n, 1));
      case N_OpApplication:
        return list(op(kid(n, 0)), kid(n, 1));
      case N_InfixExpr:
        return "(" + op(kid(n, 1)) + " " + sx(kid(n, 0)) + " " + sx(kid(n, 2)) + ")";
      case N_Times: {
        List<String> sets = new ArrayList<>();
        for (int i = 0; i < n.heirs().length; i += 2) sets.add(sx(kid(n, i)));
        return list("\\X", sets);
      }
      case N_PrefixExpr:
        return "(" + op(kid(n, 0)) + " " + sx(kid(n, 1)) + ")";
      case N_PostfixExpr:
        return "(" + op(kid(n, 1)) + " " + sx(kid(n, 0)) + ")";
      case N_FcnAppl:
        return list("[]", n);
      case N_RecordComponent:
        return "(. " + sx(kid(n, 0)) + " " + kid(n, 2).getImage() + ")";
      case N_Label: {
        SyntaxTreeNode label = kid(n, 0);
        boolean takesArgs = label.isKind(N_OpApplication);
        List<String> args = new ArrayList<>();
        if (takesArgs) for (int i = 1; i < kid(label, 1).heirs().length; i += 2) args.add("\"" + op(kid(kid(label, 1), i)) + "\"");
        return "(" + op(takesArgs ? kid(label, 0) : label) + "[" + String.join(", ", args) + "]:: " + sx(kid(n, 2)) + ")";
      }
      case N_ConjList:
        return list("and", n);
      case N_DisjList:
        return list("or", n);
      case N_ConjItem:
      case N_DisjItem:
        return sx(kid(n, 1));
      case N_QuantBound:
        return "(" + names(n, 0, "\\in") + " \\in " + sx(last(n)) + ")";
      case N_BoundQuant:
        return list(kid(n, 0).getImage().substring(1), n);
      case N_UnboundQuant:
        return "(" + kid(n, 0).getImage().substring(1) + " (" + names(n, 1, ":") + ") " + sx(last(n)) + ")";
      case N_UnboundOrBoundChoose: {
        boolean bounded = kid(n, 2).heirs().length > 0;
        return "(choose (" + names(n, 1, ":") + (bounded ? " \\in " + sx(last(kid(n, 2))) : "") + ") " + sx(last(n)) + ")";
      }
      case N_Lambda:
        return "(lambda (" + names(n, 1, ":") + ") " + sx(last(n)) + ")";
      case N_IfThenElse:
        return list("if", n);
      case N_Case:
        return list("case", n);
      case N_CaseArm:
        return "(" + sx(kid(n, 0)) + " " + sx(kid(n, 2)) + ")";
      case N_OtherArm:
        return "(other " + sx(kid(n, 2)) + ")";
      case N_Tuple:
        return list("<<", n);
      case N_SetEnumerate:
        return list("{}", n);
      case N_SubsetOf:
        return "(filter (" + names(n, 1, "\\in") + " \\in " + sx(kid(n, 3)) + ") " + sx(kid(n, 5)) + ")";
      case N_SetOfAll:
        return list("map", n);
      case N_FcnConst:
        return list("fn", n);
      case N_SetOfFcns:
        return list("->", n);
      case N_RcdConstructor:
        return list("rec", n);
      case N_SetOfRcds:
        return list("recs", n);
      case N_FieldVal:
      case N_FieldSet:
        return "(" + kid(n, 0).getImage() + " " + sx(kid(n, 2)) + ")";
      case N_Except:
        return list("except", n);
      case N_ExceptSpec: {
        StringBuilder path = new StringBuilder("(");
        for (int i = 1; i < n.heirs().length - 2; i++) {
          SyntaxTreeNode c = kid(n, i);
          boolean field = kid(c, 0).getImage().equals(".");
          path.append(field ? "." + kid(c, 1).getImage() : "[" + String.join(" ", parts(c, 0)) + "]");
        }
        return path + " " + sx(last(n)) + ")";
      }
      case N_ActionExpr:
        return list(kid(n, 0).getImage().equals("[") ? "[]_" : "<<>>_", n);
      case N_FairnessExpr:
        return "(" + kid(n, 0).getImage() + " " + sx(kid(n, 1)) + " " + sx(kid(n, 3)) + ")";
      case N_LetIn: {
        List<String> parts = parts(kid(n, 1), 0);
        parts.add(sx(kid(n, 3)));
        return list("let", parts);
      }
      case N_OperatorDefinition:
      case N_FunctionDefinition:
        return sx(last(n));
      default:
        return "?" + n.getKind();
    }
  }
}
