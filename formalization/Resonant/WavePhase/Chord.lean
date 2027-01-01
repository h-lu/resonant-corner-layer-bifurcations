module
public import Resonant.WavePhase.Phase

@[expose] public noncomputable section
namespace Corner.WavePhase
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open RayPath (State spatial Symbol)
variable {n m : ℕ} {x y p q v w : E n} {r t h C : ℝ} {z : State n} {A : Symbol n}
open PathCalc (Arc path primitive post)
variable {F : Phase A}

abbrev Chord (n : ℕ) := (E n × E n) × E n

def segment (b : Chord n) (t : ℝ) : State n := (b.1.2+t • (b.1.1-b.1.2),b.2)
def arc (n : ℕ) : Chord n →L[ℝ] Arc (State n) :=
  { toFun := fun b => ⟨fun t => segment b t,by unfold segment; fun_prop⟩
    map_add' := by
      intro a b
      apply ContinuousMap.ext
      intro t
      apply Prod.ext
      · simp only [segment,Prod.fst_add,Prod.snd_add,ContinuousMap.add_apply,
          ContinuousMap.coe_mk,add_sub_add_comm,smul_add]
        abel
      · rfl
    map_smul' := by
      intro r b
      apply ContinuousMap.ext
      intro t
      apply Prod.ext
      · change r • b.1.2 + (t:ℝ) • (r • b.1.1-r • b.1.2) =
          r • (b.1.2 + (t:ℝ) • (b.1.1-b.1.2))
        rw [← smul_sub,smul_add,smul_comm]
      · rfl
    cont := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      change Continuous (fun b : Chord n × unitInterval => segment b.1 b.2)
      unfold segment
      fun_prop }

namespace Phase
variable (F : Phase A)
def flow (b : Chord n) := post (RayPath.spatial_reg F.smooth) (arc n b)
def mixed (b : Chord n) := primitive (E n) (F.flow b) 1

lemma mixed_reg : ContDiff ℝ ∞ F.mixed :=
  (ContinuousMap.evalCLM ℝ (M := E n) (1:unitInterval)).contDiff.comp
    ((primitive (E n)).contDiff.comp
      ((PathCalc.smooth (RayPath.spatial_reg F.smooth)).comp (arc n).contDiff))

lemma mixed_eq (b : Chord n) :
    F.mixed b = ∫ t in (0:ℝ)..1, spatial F.S (segment b t) := by
  rw [mixed,PathCalc.primitive_apply]
  apply intervalIntegral.integral_congr
  intro t ht
  change t ∈ uIcc (0:ℝ) 1 at ht
  rw [uIcc_of_le zero_le_one] at ht
  rw [PathCalc.on_interval _ ht]
  rfl

lemma diagonal (x p : E n) : F.mixed ((x,x),p) = spatial F.S (x,p) := by
  rw [mixed_eq]
  simp [segment,intervalIntegral.integral_const]

lemma outer (x y : E n) (hp : 3 ≤ ‖p‖) : F.mixed ((x,y),p) = p := by
  rw [mixed_eq]
  have he (t : ℝ) : spatial F.S (segment ((x,y),p) t) = p := by
    rw [spatial_eq (F.tail (segment ((x,y),p) t) hp),lin_spatial]; rfl
  simp_rw [he]
  simp

end Phase

end Corner.WavePhase
