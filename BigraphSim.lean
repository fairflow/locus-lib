import BigraphSim.Data
import BigraphSim.Comp
import BigraphSim.Ren
import BigraphSim.TensorId
import BigraphSim.Props
import BigraphSim.Inst
import BigraphSim.Rule
import BigraphSim.Occ
import BigraphSim.Match
import BigraphSim.MatchFast
import BigraphSim.Run
import BigraphSim.History
import BigraphSim.Term
import BigraphSim.Prov
import BigraphSim.Canon
import BigraphSim.Count
import BigraphSim.Erase
import BigraphSim.Notation

/-! BigraphSim: bigraphs as data, the builder, the data operations each
    proved against the library, rules as data, the occurrence checker
    (proved sound), the matcher (untrusted, filtered by the checker), small
    and large step, and a branching history (every path certified); provenance of controls
    (invariants transfer along certified reactions). -/
