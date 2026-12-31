//! What the `CommunityModules` work out in Java of numbers with a fraction, and of drawings: `ChiSquare` of `Statistics`, and
//! `SVGElemToString` and `NodeOfRingNetwork` of `SVG`. The sines and such are those of the crate `libm`, so that they are the same
//! on every machine, as Java's are.

use crate::value::{Out, Val, Values, fault};

/// The text of an element of a drawing: a record of its name, its attributes, the elements in it and its text.
pub(crate) fn svg(vals: &Values, elem: Val, out: &mut String) -> Out<()> {
    let field = |name: &str| match vals.domain_of(elem)? {
        Some(names) if elem != crate::value::EMPTY_SEQ && vals.elems(names)?.contains(&vals.str(name)) => vals.apply(elem, vals.str(name)),
        _ => fault(format!("an element of an SVG is a record with a `{name}`, and this is {}", vals.show(elem))),
    };
    let string = |v: Val, what: &str| match vals.as_str(v) {
        Some(s) => Ok(s),
        None => fault(format!("{what} of an element of an SVG is a string, and this is {}", vals.show(v))),
    };
    let name = string(field("name")?, "the `name`")?;
    out.push('<');
    out.push_str(name);
    let attrs = field("attrs")?;
    for &key in names(vals, attrs)? {
        out.push(' ');
        out.push_str(&string(key, "the name of an attribute")?.replace('_', "-"));
        out.push_str("='");
        out.push_str(string(vals.apply(attrs, key)?, "an attribute")?);
        out.push('\'');
    }
    out.push('>');
    let text = field("innerText")?;
    out.push_str(&string(text, "the `innerText`")?.replace("<<", "&lt;&lt;").replace(">>", "&gt;&gt;"));
    let children = field("children")?;
    for &at in names(vals, children)? {
        svg(vals, vals.apply(children, at)?, out)?;
    }
    out.push_str("</");
    out.push_str(name);
    out.push('>');
    Ok(())
}

/// The arguments of a function, in order.
fn names(vals: &Values, f: Val) -> Out<&[Val]> {
    match vals.domain_of(f)? {
        Some(dom) => vals.elems(dom),
        None => fault(format!("expected a record or a sequence in an element of an SVG, found {}", vals.show(f))),
    }
}

/// The place of the `n`th of `m` nodes on a circle.
#[expect(clippy::cast_possible_truncation, reason = "as in Java: toward zero, the nearest that there is, and 0 for no number")]
pub(crate) fn ring(vals: &Values, args: &[Val]) -> Out<Val> {
    let ints: Option<Vec<f64>> = args.iter().map(|&v| vals.as_int(v).map(f64::from)).collect();
    let Some(&[cx, cy, radius, n, m]) = ints.as_deref() else {
        let all: Vec<_> = args.iter().map(|&v| vals.show(v)).collect();
        return fault(format!("NodeOfRingNetwork({}), which aren't all integers", all.join(", ")));
    };
    let angle = 2.0 * std::f64::consts::PI / m * n;
    let (x, y) = ((cx + radius * libm::cos(angle)) as i32, (cy + radius * libm::sin(angle)) as i32);
    vals.fun_of(&[(vals.str("x"), vals.int(x)), (vals.str("y"), vals.int(y))])
}

/// Whether what was counted fits what was expected: by a chi-square test, there is no less than a chance of `alpha` to be that
/// far off or more.
pub(crate) fn chi_square(vals: &Values, expected: Val, actual: Val, alpha: Val) -> Out<bool> {
    let numbers = |f: Val, least: i32| {
        let Some(dom) = vals.domain_of(f)? else {
            return fault(format!("ChiSquare of {}, which isn't a function", vals.show(f)));
        };
        let numbers = vals.elems(dom)?.iter().map(|&x| {
            let v = vals.apply(f, x)?;
            match vals.as_int(v) {
                Some(n) if n >= least => Ok(f64::from(n)),
                _ => fault(format!("ChiSquare of {}, which has to be an integer from {least} on", vals.show(v))),
            }
        });
        numbers.collect::<Out<Vec<_>>>()
    };
    let (expected, actual) = (numbers(expected, 1)?, numbers(actual, 0)?);
    if expected.len() != actual.len() || expected.len() < 2 {
        return fault(format!("ChiSquare of {} and {} numbers, which have to be as many, and two or more", expected.len(), actual.len()));
    }
    let Some(alpha) = vals.as_str(alpha).and_then(fraction).filter(|a| *a > 0.0 && *a <= 0.5) else {
        return fault(format!("ChiSquare with {}, which has to be a string with a number over 0 and up to 0.5", vals.show(alpha)));
    };
    let (sum, of): (f64, f64) = (expected.iter().sum(), actual.iter().sum());
    let ratio = of / sum;
    let far: f64 = expected.iter().zip(&actual).map(|(e, a)| (a - ratio * e) * (a - ratio * e) / (ratio * e)).sum();
    #[expect(clippy::cast_precision_loss, reason = "nobody writes down that many")]
    let free = (expected.len() - 1) as f64;
    // With nothing counted there is no number, and that isn't less than any.
    Ok(far.is_nan() || at_least(free / 2.0, far / 2.0) >= alpha)
}

/// The number in a string, as Java reads one. Not `NaN`, `Infinity` and those with a power of two, which nobody means here.
fn fraction(s: &str) -> Option<f64> {
    let s = s.trim_matches(|c: char| c <= ' ');
    let s = s.strip_suffix(['d', 'D', 'f', 'F']).unwrap_or(s);
    s.bytes().all(|b| b.is_ascii_digit() || b"+-.eE".contains(&b)).then(|| s.parse().ok())?
}

/// The upper regularized gamma function, `Q(a, x)`: the chance to be at `x` or more.
fn at_least(shape: f64, x: f64) -> f64 {
    if x <= 0.0 {
        return 1.0;
    }
    let scale = libm::exp(shape * libm::log(x) - x - libm::lgamma(shape));
    if x < shape + 1.0 {
        // The series of the lower one.
        let (mut term, mut sum, mut by) = (1.0 / shape, 1.0 / shape, shape);
        while term > sum * 1e-17 {
            by += 1.0;
            term *= x / by;
            sum += term;
        }
        return 1.0 - scale * sum;
    }
    // The continued fraction, by Lentz.
    let mut under = x + 1.0 - shape;
    let (mut up, mut down) = (f64::MAX, 1.0 / under);
    let mut value = down;
    let mut round = 0.0;
    loop {
        round += 1.0;
        let over = -round * (round - shape);
        under += 2.0;
        down = 1.0 / (over * down + under);
        up = under + over / up;
        value *= up * down;
        // Past this many it is as near as it gets.
        if (up * down - 1.0).abs() < 1e-15 || round > 1e6 {
            return scale * value;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The numbers of tables of the chi-square distribution.
    #[test]
    fn chances_are_those_of_the_tables() {
        for (free, far, chance) in [
            (1.0, 3.841_458_820_694_124, 0.05),
            (1.0, 6.634_896_601_021_213, 0.01),
            (2.0, 4.605_170_185_988_091, 0.1),
            (5.0, 11.070_497_693_516_35, 0.05),
            (10.0, 9.341_817_765_591_967, 0.5),
            (100.0, 124.342_113_404_004_07, 0.05),
        ] {
            let is = at_least(free / 2.0, far / 2.0);
            assert!((is - chance).abs() < 1e-12, "{free} {far}: {is}, not {chance}");
        }
        // With two degrees of freedom it is `e ^ (-x / 2)`.
        for i in 1..200 {
            let x = f64::from(i) / 4.0;
            let (is, exact) = (at_least(1.0, x), libm::exp(-x));
            assert!((is - exact).abs() <= 1e-14, "{x}: {is}, not {exact}");
        }
    }

    #[test]
    fn a_number_is_read_as_java_reads_it() {
        for (s, is) in
            [("0.05", Some(0.05)), (" 5e-2d ", Some(0.05)), (".5", Some(0.5)), ("1.", Some(1.0)), ("x", None), ("nan", None), ("", None)]
        {
            assert_eq!(fraction(s), is, "{s}");
        }
    }
}
