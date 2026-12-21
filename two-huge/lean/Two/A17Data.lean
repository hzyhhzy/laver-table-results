import Two.A17Builder

set_option maxHeartbeats 450000000
set_option maxRecDepth 30000
run_cmd Lean.Elab.Command.liftCoreM (Q5Bounds.FiniteTable.A17Gen.emit 17)
