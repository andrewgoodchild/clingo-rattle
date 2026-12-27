//! Strongly connected components, by Tarjan's algorithm with a stack of its own.

const UNSEEN: usize = usize::MAX;

/// Each component comes after all those that it leads to.
pub fn find(edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let count = edges.len();
    let mut out = Vec::new();
    let (mut number, mut low, mut on_stack) = (vec![UNSEEN; count], vec![0; count], vec![false; count]);
    let (mut stack, mut next) = (Vec::new(), 0);
    for root in 0..count {
        if number[root] != UNSEEN {
            continue;
        }
        let mut calls: Vec<(usize, usize)> = vec![(root, 0)];
        while let Some((node, at)) = calls.pop() {
            if at == 0 {
                number[node] = next;
                low[node] = next;
                next += 1;
                stack.push(node);
                on_stack[node] = true;
            }
            if at < edges[node].len() {
                let to = edges[node][at];
                calls.push((node, at + 1));
                if number[to] == UNSEEN {
                    calls.push((to, 0));
                } else if on_stack[to] {
                    low[node] = low[node].min(number[to]);
                }
                continue;
            }
            if low[node] == number[node] {
                let mut component = Vec::new();
                while let Some(it) = stack.pop() {
                    on_stack[it] = false;
                    component.push(it);
                    if it == node {
                        break;
                    }
                }
                out.push(component);
            }
            if let Some((parent, _)) = calls.last() {
                low[*parent] = low[*parent].min(low[node]);
            }
        }
    }
    out
}
