module
public import wave3.higher_freeness.low_rotation
public import wave3.higher_freeness.low_data

@[expose] public section
namespace Wave3.HigherFreeness.Low
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

theorem indices2 : Complete 2 data2 := by
  unfold Complete
  decide +kernel

theorem pairs2 : Paired data2 := by
  unfold Paired
  decide +kernel

theorem indices3 : Complete 3 data3 := by
  unfold Complete
  decide +kernel

theorem pairs3 : Paired data3 := by
  unfold Paired
  decide +kernel

theorem indices4 : Complete 4 data4 := by
  unfold Complete
  decide +kernel

theorem pairs4 : Paired data4 := by
  unfold Paired
  decide +kernel

theorem indices5 : Complete 5 data5 := by
  unfold Complete
  decide +kernel

theorem pairs5 : Paired data5 := by
  unfold Paired
  decide +kernel
end Wave3.HigherFreeness.Low
