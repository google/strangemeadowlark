// Copyright 2023 the strangemeadowlark authors
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//      http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

#![allow(unused_variables)]
#![allow(dead_code)]

mod arena;
pub mod binding;
mod id_gen;
mod mir;
mod parse;
pub mod pretty;
mod print;
mod quote;
mod resolve;
mod scan;
mod syntax;
mod token;
pub mod types;
mod value;
mod walk;

use id_gen::ID_GEN;

pub use arena::Arena;
pub use binding::{Binding, BindingIndex, Function, Module, Scope};
pub use mir::{
    BinOp, Block, BlockData, FuncDescriptor, Instruction, LOCAL_RETURN, Local, LocalDef, Lowered,
    MirBuilder, Operand, ParamKind, Place, Projection, Ref, Rvalue, Terminator, UnOp,
};
pub use parse::{Mode, ParseError, parse, parse_expr, parse_with_mode};
pub use print::Printer;
pub use resolve::{FileUnitWithModule, resolve_file};
pub use syntax::*;
pub use token::*;
pub use value::{StarlarkType, Value};
pub use walk::{Node, NodeIterator};
