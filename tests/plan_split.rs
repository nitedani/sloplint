//! What `split-module` answers that the binary prints: a low-cohesion class names its groups.

mod support;

use support::{json, write};
use tempfile::TempDir;

#[test]
fn a_low_cohesion_class_names_each_group_largest_first() {
    let td = TempDir::new().unwrap();
    let class = "export class Store {\n  private readonly users: string[] = []\n  private readonly prices: number[] = []\n\
        addUser(name: string) {\n    this.users.push(name)\n  }\n  countUsers() {\n    return this.users.length\n  }\n\
        removeUser(name: string) {\n    this.users.splice(this.users.indexOf(name), 1)\n  }\n\
        addPrice(price: number) {\n    this.prices.push(price)\n  }\n  total() {\n    return this.prices.reduce((a, b) => a + b, 0)\n  }\n\
        average() {\n    return this.total() / this.prices.length\n  }\n  highest() {\n    return Math.max(...this.prices)\n  }\n}\n";
    write(td.path(), "src/store.ts", class);
    let (_, report) = json(td.path(), &["--only", "low-cohesion-class", "--fail-on", "none"]);
    let notes: Vec<&str> = report["findings"][0]["witness"].as_array().unwrap().iter().map(|w| w["note"].as_str().unwrap()).collect();
    assert_eq!(
        notes,
        [
            "4 method(s), 12 line(s): `addPrice`, `total`, `average`, `highest`; field(s) `prices`",
            "3 method(s), 9 line(s): `addUser`, `countUsers`, `removeUser`; field(s) `users`",
        ]
    );
}
