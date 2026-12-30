module

public import GraphPuzzles.NineHalves.S2Statements
public import GraphPuzzles.NineHalves.S2NumBasic

@[expose] public section

/-! # Graph properties of a frame -/

namespace GraphPuzzles
namespace NineHalves
namespace S2Num

theorem preGraphStatement : PreGraphStatement := fun _ _ F ↦
  ⟨degree_graph F, fun hn ↦ ⟨graph_isSimple F hn, ⟨display F⟩⟩,
    permIso F, permIso_vertex F, permIso_rim F, permIso_spoke F⟩

end S2Num
end NineHalves
end GraphPuzzles
