import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164576_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.not, [6]⟩, ⟨.not, [7]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [8, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_164576_aux

theorem PEqualNP.Outside.L_meta_164576 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (730144440575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_164576_aux.witness,
   by simp [PEqualNP.Outside.L_meta_164576_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
