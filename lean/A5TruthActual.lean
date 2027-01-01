import A5TruthData00
import A5TruthRow01P00
import A5TruthRow02P00
import A5TruthRow03P00
import A5TruthRow04P00
import A5TruthRow04P01
import A5TruthRow05P00
import A5TruthRow05P01
import A5TruthRow05P02
import A5TruthRow05P03
import A5TruthRow06P00
import A5TruthRow06P01
import A5TruthRow06P02
import A5TruthRow06P03
import A5TruthRow07P00
import A5TruthRow07P01
import A5TruthRow07P02
import A5TruthRow07P03
import A5TruthRow07P04
import A5TruthRow07P05
import A5TruthRow07P06
import A5TruthRow07P07
import A5TruthRow07P08
import A5TruthRow07P09
import A5TruthRow08P00
import A5TruthRow08P01
import A5TruthRow08P02
import A5TruthRow08P03
import A5TruthRow08P04
import A5TruthRow08P05
import A5TruthRow08P06
import A5TruthRow08P07
import A5TruthRow08P08
import A5TruthRow08P09
import A5TruthRow08P10
import A5TruthRow09P00
import A5TruthRow09P01
import A5TruthRow09P02
import A5TruthRow09P03
import A5TruthRow09P04
import A5TruthRow09P05
import A5TruthRow09P06
import A5TruthRow09P07
import A5TruthRow09P08
import A5TruthRow10P00
import A5TruthRow10P01
import A5TruthRow10P02
import A5TruthRow10P03
import A5TruthRow10P04
import A5TruthRow10P05
import A5TruthRow11P00
import A5TruthRow11P01
import A5TruthRow11P02
import A5TruthRow11P03
import A5TruthRow11P04
import A5TruthRow11P05
import A5TruthRow11P06
import A5TruthRow12P00
import A5TruthRow12P01
import A5TruthRow12P02
import A5TruthRow12P03
import A5TruthRow13P00
import A5TruthRow13P01
import A5TruthRow14P00
import A5TruthRow14P01
namespace A5.Interval.Seven
open A5.Interval
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem tg0:TruthGood step 0 truth0:=by
  intro i hi;change i<2 at hi;have o:i=0 ∨ i=1:=by omega
  rcases o with rfl|rfl <;> decide +kernel
theorem tg1:TruthGood step 1 truth1:=truthStep tg0 (fun i hi=>br1_0 i (Nat.zero_le i) hi)
theorem tg2:TruthGood step 2 truth2:=truthStep tg1 (fun i hi=>br2_0 i (Nat.zero_le i) hi)
theorem tg3:TruthGood step 3 truth3:=truthStep tg2 (fun i hi=>br3_0 i (Nat.zero_le i) hi)
theorem tg4:TruthGood step 4 truth4:=truthStep tg3 (fun i hi=>(segMerge br4_0 br4_128) i (Nat.zero_le i) hi)
theorem tg5:TruthGood step 5 truth5:=truthStep tg4 (fun i hi=>(segMerge (segMerge br5_0 br5_128) (segMerge br5_256 br5_384)) i (Nat.zero_le i) hi)
theorem tg6:TruthGood step 6 truth6:=truthStep tg5 (fun i hi=>(segMerge (segMerge br6_0 br6_128) (segMerge br6_256 br6_384)) i (Nat.zero_le i) hi)
theorem tg7:TruthGood step 7 truth7:=truthStep tg6 (fun i hi=>(segMerge (segMerge (segMerge br7_0 br7_128) (segMerge br7_256 (segMerge br7_384 br7_512))) (segMerge (segMerge br7_640 br7_768) (segMerge br7_896 (segMerge br7_1024 br7_1152)))) i (Nat.zero_le i) hi)
theorem tg8:TruthGood step 8 truth8:=truthStep tg7 (fun i hi=>(segMerge (segMerge (segMerge br8_0 br8_128) (segMerge br8_256 (segMerge br8_384 br8_512))) (segMerge (segMerge br8_640 (segMerge br8_768 br8_896)) (segMerge br8_1024 (segMerge br8_1152 br8_1280)))) i (Nat.zero_le i) hi)
theorem tg9:TruthGood step 9 truth9:=truthStep tg8 (fun i hi=>(segMerge (segMerge (segMerge br9_0 br9_128) (segMerge br9_256 br9_384)) (segMerge (segMerge br9_512 br9_640) (segMerge br9_768 (segMerge br9_896 br9_1024)))) i (Nat.zero_le i) hi)
theorem tg10:TruthGood step 10 truth10:=truthStep tg9 (fun i hi=>(segMerge (segMerge br10_0 (segMerge br10_128 br10_256)) (segMerge br10_384 (segMerge br10_512 br10_640))) i (Nat.zero_le i) hi)
theorem tg11:TruthGood step 11 truth11:=truthStep tg10 (fun i hi=>(segMerge (segMerge br11_0 (segMerge br11_128 br11_256)) (segMerge (segMerge br11_384 br11_512) (segMerge br11_640 br11_768))) i (Nat.zero_le i) hi)
theorem tg12:TruthGood step 12 truth12:=truthStep tg11 (fun i hi=>(segMerge (segMerge br12_0 br12_128) (segMerge br12_256 br12_384)) i (Nat.zero_le i) hi)
theorem tg13:TruthGood step 13 truth13:=truthStep tg12 (fun i hi=>(segMerge br13_0 br13_128) i (Nat.zero_le i) hi)
theorem tg14:TruthGood step 14 truth14:=truthStep tg13 (fun i hi=>(segMerge br14_0 br14_128) i (Nat.zero_le i) hi)
#print axioms tg14
end A5.Interval.Seven
