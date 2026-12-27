//! Strongly connected components, by Tarjan's algorithm with a stack of its own.

use crate::Lists;

const UNSEEN: u32 = u32::MAX;

/// Each component comes after all those that it leads to.
pub fn find(edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let edges = Lists::from(edges.len(), |add| {
        for (from, all) in edges.iter().enumerate() {
            all.iter().for_each(|it| add(from, *it));
        }
    });
    let mut out = Vec::new();
    each(&edges, &mut |all| out.push(all.iter().map(|it| *it as usize).collect()));
    out
}

/// As `find` does, but it only shows them.
pub fn each(edges: &Lists, show: &mut dyn FnMut(&[u32])) {
    let count = edges.len();
    let (mut number, mut low, mut on_stack) = (vec![UNSEEN; count], vec![0; count], vec![false; count]);
    let (mut stack, mut calls, mut next): (Vec<u32>, Vec<(u32, u32)>, u32) = (Vec::new(), Vec::new(), 0);
    let mut component = Vec::new();
    for root in 0..count {
        if number[root] != UNSEEN {
            continue;
        }
        calls.push((root as u32, 0));
        while let Some((node, at)) = calls.pop() {
            let from = node as usize;
            if at == 0 {
                number[from] = next;
                low[from] = next;
                next += 1;
                stack.push(node);
                on_stack[from] = true;
            }
            if let Some(to) = edges.of(from).get(at as usize) {
                calls.push((node, at + 1));
                let to = *to as usize;
                if number[to] == UNSEEN {
                    calls.push((to as u32, 0));
                } else if on_stack[to] {
                    low[from] = low[from].min(number[to]);
                }
                continue;
            }
            if low[from] == number[from] {
                while let Some(it) = stack.pop() {
                    on_stack[it as usize] = false;
                    component.push(it);
                    if it == node {
                        break;
                    }
                }
                show(&component);
                component.clear();
            }
            if let Some((parent, _)) = calls.last() {
                let parent = *parent as usize;
                low[parent] = low[parent].min(low[from]);
            }
        }
    }
}
