module
public import Resonant.ShapeBox.Hub

@[expose] public noncomputable section
namespace Corner.ShapeBox
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Away Mixed JetPull Strip
open ShapeStrip ShapeCut ShapeKinetic ShapeSlide
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {ι : Type} {R : Regime ι} {p : ι → Plane} {d : ι → ℝ}
  {S : Scale} {i j : Axis} {m n k : ℕ} {ρ h t z x C : ℝ} {q : Plane}
  {v : Normal} {P : Revolution} {B : Block v P} {U : ShapeODE.Profile}
  {F : ι → ShapeCut.Box → ℝ}

def cycle (B : Block v P) (S : Scale) (i j : Axis) (x : ℝ)
    (q : {q : Plane // B.Regular q.1 q.2}) (z t : ℝ) :=
  Strip.correction S (B.Y q.val.1) q.val.2 i j (z,t+x)

lemma periodic (B : Block v P) (S : Scale) (i j : Axis) :
    Function.Periodic (cycle B S i j) period := by
  intro x
  funext q z t
  unfold cycle
  rw [← add_assoc]
  exact (q.property.corrected S i j).per _ _

lemma reduce {l₀ : ι} (hd : B.OpenAt (d l₀) (R.h l₀)) (h₀ : 0 < R.h l₀) (S : Scale)
    (i j : Axis) (p : Plane) :
    ∃ c ∈ Icc (0:ℝ) 1, ∃ q : Plane, InBand (R.h l₀) q ∧ q.2 ∈ Icc 0 period ∧
      ∀ᶠ y : Hub in 𝓝 0,
        OperatorJets.shifted B S i j (shift d R l₀) Prod.snd y p =
          c * OperatorJets.shifted B S i j (shift d R l₀) Prod.snd y q := by
  have hh := (shift_smooth d R l₀).continuous.continuousAt (x := 0)
  rw [ContinuousAt,shift_zero] at hh
  have ho : ∀ᶠ y in 𝓝 (0:Hub), B.Regular (shift d R l₀ y).1 (shift d R l₀ y).2 :=
    hh.eventually hd
  by_cases hp : InBand (R.h l₀) p
  · obtain ⟨x,hx,he⟩ := (periodic B S i j).exists_mem_Ico₀ Meridian.positive p.2
    refine ⟨1,right_mem_Icc.mpr zero_le_one,(p.1,x),hp,Ico_subset_Icc_self hx,?_⟩
    filter_upwards [ho] with y hy
    rw [one_mul]
    exact congrFun (congrFun (congrFun he ⟨_,hy⟩) (y.2.1.1+p.1)) y.2.1.2
  refine ⟨0,left_mem_Icc.mpr zero_le_one,(0,0),?_,left_mem_Icc.mpr Meridian.positive.le,?_⟩
  · change |(0:ℝ)| ≤ _
    rw [abs_zero,Rlog]; positivity
  have ht : Tendsto (fun y => 2 * Rlog (shift d R l₀ y).2) (𝓝 (0:Hub)) (𝓝 (2*Rlog (R.h l₀))) :=
    ((OpTime.log_smooth h₀).continuousAt.tendsto.comp ((continuous_snd.tendsto (d l₀,R.h l₀)).comp hh)).const_mul 2
  have hu : Tendsto (fun y : Hub => |(y.2.1+p).1|) (𝓝 0) (𝓝 |p.1|) := by
    have hc : Continuous (fun y : Hub => |(y.2.1+p).1|) := by fun_prop
    simpa only [Prod.snd_zero,Prod.fst_zero,zero_add] using hc.tendsto 0
  filter_upwards [ho,ht.eventually_lt hu (lt_of_not_ge hp)] with y hy he
  rw [zero_mul]
  exact (hy.corrected S i j).off _ (not_le_of_gt he)

end Corner.ShapeBox
