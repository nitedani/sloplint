//! Matched pairs use the same code. Only what the comment adds changes.
mod support;
use std::collections::BTreeSet;

const ACTIONS: [(&str, &str, &str); 50] = [
    ("retryCount++", "Increment retry count", "The first delivery counts toward the provider's limit of three."),
    ("--activeReaders", "Decrement the active readers", "Decrement active readers before releasing the file lock."),
    ("cursor++", "Advance cursor", "Offsets are in bytes, even for UTF-16 input."),
    ("state.frameIndex++", "Increment the frame index", "Frame zero belongs to the decoder."),
    ("pendingJobs--", "Decrease pending jobs", "Underflow means that two callbacks claimed the same job."),
    ("attempts += 1", "Increase attempts", "Only failed writes count against the budget."),
    ("++nextId", "Increment next ID", "Zero is reserved by the old API."),
    ("--semaphore", "Decrement semaphore", "A negative count represents the number of waiters."),
    ("queueLength--", "Decrement queue length", "The queue length includes the currently running task."),
    ("totalBytes++", "Increment total bytes", "The trailing NUL is included in this measurement."),
    ("cache.clear()", "Clear the cache", "Clear the cache before notifying subscribers."),
    ("sendMessage()", "Send the message", "Send the message after registering the listener."),
    ("loadUserProfile(id)", "Load user profile", "A suspended account can still have a public profile."),
    ("writeHeader()", "Write header", "The wire format requires little endian fields."),
    ("saveFile(path)", "Save the file", "Save the file first or the editor will drop the buffer."),
    ("closeSocket()", "Close the socket", "Closing here prevents a second read from starving the worker."),
    ("flushBuffers()", "Flush the buffers", "The signal handler skips pending writes."),
    ("readConfig()", "Read the config", "Only the parent process can open this file."),
    ("notifyListeners()", "Notify listeners", "Listeners may reenter this function."),
    ("updateStatus()", "Update status", "Update the status only after the commit is durable."),
    ("return result", "Return the result", "The caller owns the returned buffer."),
    ("return sessionId", "Returns the session ID", "Session IDs expire after five minutes."),
    ("return currentUser", "Return current user", "Deleted users are still visible during recovery."),
    ("return total", "Return total", "The total excludes cancelled transfers."),
    ("return errorCode", "Returns the error code", "A negative value indicates an OS error."),
    ("return false", "Return false", "False tells the caller to retry."),
    ("return cachedValue", "Return cached value", "Stale reads are allowed while offline."),
    ("return nextPage", "Return the next page", "Page numbers start at one."),
    ("return payload", "Return payload", "The payload aliases the input."),
    ("return fallback", "Return the fallback", "Older clients do not send a locale."),
    ("ready = true", "Set ready to true", "Readers must observe the new epoch first."),
    ("state.error = null", "Set error to null", "Resetting the error lets a user retry."),
    ("userName = name", "Set the user name", "The identity service requires NFC."),
    ("timerId = null", "Set timer ID to null", "A timer ID may be zero on this platform."),
    ("running = false", "Set running to false", "Stop accepting work before draining the queue."),
    ("const bodyText = read()", "Read body text", "The response body is single use."),
    ("const accessToken = getToken()", "Get the access token", "A rotated token invalidates all earlier sessions."),
    ("const request = createRequest()", "Create request", "One request per transaction avoids duplicate billing."),
    ("const options = parseOptions()", "Parse the options", "Reject unknown options for compatibility with the native API."),
    ("const handle = openFile()", "Open the file", "The file must outlive the memory map."),
    ("if (ready) return", "Check if ready", "A ready worker may already be processing the next message."),
    ("if (isValid) save()", "Check if valid", "The schema forbids empty prefixes."),
    ("if (hasPermission) read()", "Check permission", "Permissions can change while the dialog is open."),
    ("if (isEmpty) return", "Check if empty", "An empty list is different from an absent one."),
    ("if (connected) send()", "Check if connected", "A remote close can race with the next write."),
    ("delete state.session", "Delete the session", "Absent and undefined serialize differently."),
    ("throw error", "Throw the error", "The outer handler retries this exception."),
    ("resetCounter()", "Reset counter", "The counter wraps at the ABI boundary."),
    ("validateInput(data)", "Validate the input", "Validation must precede indexing."),
    ("encodeMessage(data)", "Encode message", "The peer accepts only ASCII."),
];

const PROSE: [(&str, &str); 25] = [
    ("It is worth noting the result.", "Example: It is worth noting the result."),
    ("Let's dive in.", "The error reads 'let’s dive in'."),
    ("It's important to note the cache.", "See [It's important to note](guide.md)."),
    ("In the realm of code.", "Diagnostic: “In the realm of code.”"),
    ("Delve into the code.", "The command is `delve into the code`."),
    ("A robust cache — fast too.", "Copyright 2024 Robust and Seamless"),
    ("A robust and seamless tool.", "Use robust regression to calculate leverage scores."),
    ("This isn't a cache. It's the truth.", "@example This isn't a cache. It's the truth."),
    ("Here's the thing.", "See https://example.com/robust/seamless"),
    ("A holistic, comprehensive approach.", "@ts-expect-error robust seamless"),
    ("Moving on to the next step.", "Never enter the next step until the writer exits."),
    ("Now for the next step.", "See issue #921 for a counterexample."),
    ("Let's get started.", "The protocol requires the lock to be held."),
    ("That concludes this section.", "The decoder must not allocate in a signal handler."),
    ("Let's move on.", "Exemple de message : « robust and seamless »."),
    ("This makes everything better.", "This makes retries safe after a timeout."),
    ("This improves the overall experience.", "The p95 latency fell from 80 ms to 12 ms."),
    ("For a better user experience.", "Avoid a crash on older versions of Android."),
    ("A powerful and flexible solution.", "SPDX-License-Identifier: robust seamless"),
    ("An elegant and efficient solution.", "Generated by robust seamless. Do not edit."),
    ("This provides a better experience.", "Der robuste Parser meldet „robust seamless“."),
    ("This makes the process easier.", "A shorter timeout loses replies on busy hosts."),
    ("This makes our code cleaner.", "Clients before v4 cannot read the long header."),
    ("This makes things simpler.", "The caller must release the borrowed pointer."),
    ("This improves readability.", "Do not reorder; these writes establish a happens-before edge."),
];

#[test]
fn distinguishes_explanations_from_narration() {
    let dir = tempfile::tempdir().unwrap();
    let mut cases = ACTIONS.to_vec();
    cases.extend(PROSE.map(|(p, n)| ("work()", p, n)));
    for intro in [
        "This handles the necessary processing",
        "Perform the required operations",
        "Handle the relevant details",
        "This helper takes care of things",
        "Process the data as needed",
    ] {
        for code in ["pack()", "erase()", "sort()", "wait()", "listen()"] {
            cases.push((code, intro, "Unsafe ABI boundary. The native caller owns the returned pointer."));
        }
    }
    assert_eq!(cases.len(), 100);
    let mut src = String::new();
    for (i, (code, yes, no)) in cases.iter().enumerate() {
        for (prefix, comment) in [("bad", yes), ("good", no)] {
            src.push_str(&format!("export function {prefix}{i}() {{\n  // {comment}\n  {code}\n}}\n"));
        }
    }
    support::write(dir.path(), "src/actions.ts", &src);
    let (_, report) = support::json(dir.path(), &["--only", "ai-prose-comment"]);
    let lines: BTreeSet<_> = report["findings"].as_array().unwrap().iter().map(|f| f["span"]["line"].as_u64().unwrap() as usize).collect();
    let missed: Vec<_> = cases.iter().enumerate().filter(|(i, _)| !lines.contains(&(i * 8 + 2))).map(|(_, x)| x.1).collect();
    let false_positives: Vec<_> = lines.iter().filter(|l| *l % 8 != 2).map(|l| src.lines().nth(l - 1).unwrap()).collect();
    let tp = 100 - missed.len();
    let lexical = (50..60).filter(|i| lines.contains(&(i * 8 + 2))).count();
    eprintln!("true positives {tp}, old lexical {lexical}/10, missed {missed:?}, false positives {false_positives:?}");
    assert_eq!(lexical, 10);
    assert!(tp >= 90 && tp * 100 >= 95 * lines.len());
}

#[test]
fn precise_phrase_keeps_the_explanation() {
    let dir = tempfile::tempdir().unwrap();
    let text = "export function run() {\n  // Increment retry count. Each provider charges per attempt.\n  retryCount++\n}\n";
    support::write(dir.path(), "src/run.ts", text);
    let (_, r) = support::json(dir.path(), &["--only", "ai-prose-comment"]);
    let s = &r["findings"][0]["span"];
    assert_eq!(&text[s["start"].as_u64().unwrap() as usize..s["end"].as_u64().unwrap() as usize], "Increment retry count");
}

#[test]
fn distinguishes_technical_terms_from_promises_in_the_same_paragraph() {
    let dir = tempfile::tempdir().unwrap();
    let text =
        "Measure leverage ratios with a robust estimator.\n\nUse a robust loss. The tool promises seamless and comprehensive support.\n";
    support::write(dir.path(), "notes.md", text);
    let (_, r) = support::json(dir.path(), &["--only", "ai-prose-comment"]);
    let findings = r["findings"].as_array().unwrap();
    assert_eq!(findings.len(), 1);
    let s = &findings[0]["span"];
    assert_eq!(&text[s["start"].as_u64().unwrap() as usize..s["end"].as_u64().unwrap() as usize], "seamless");
}
