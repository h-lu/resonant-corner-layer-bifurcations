module
public import Resonant.LayerMatch.Tiny

@[expose] public noncomputable section
namespace Corner.LayerMatch
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce Cluster
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Cluster.Spectrum β U h} {T : Frame B k} 
variable {Z : Frame B k} {M : MatrixR k} {W : E k → X B}
variable {y₁ y₂ b₁ : XC B} {ζ ζ' : ComplexAmp k} {K : Op B}
variable  {e : Fin k → Field N} {φ₁ : E N → ℂ}
    {C : ClusterChart N k} {F : ComplexGraph N k}
variable {A₀ : ChartData B k} {L L₀ : ℝ}

open Away Isolate
variable {ι : Type} {R : Regime ι} {Λ δ τ : ι → ℝ}
    {V W₀ Q : ι → X B} {T₀ : ι → Frame B k} {D₀ : ι → MatrixR k}
    {P₁ : ι → Cluster.System B k} {ξ₀ : ι → E k} {A₁ : ι → ChartData B k} {S₀ : ι → Set ℝ}
    {Y Y' : Type} [NormedAddCommGroup Y] [NormedAddCommGroup Y'] {f₁ f₂ f₃ f₄ : ι → Y}
open Mixed Crossing
open RankOne (boxes boxes_fst boxes_small boxes_iff boxed narrow narrow_iff narrowed narrow_var
  shrink_fst inv_power)
open LogBounds (ref)
variable {F₀ : ι → Frame B k} {M₀ : ι → MatrixR k} {l : ι → Cluster.Levels k}
  {d : ℝ}

open CenterMotion
variable {M' : ℕ} {θ H T' J' L' P A' : ℝ}
    {ν₀ : Normal} {Y₀ : Cylinder} {L₁ : Corner.Levels} {ψ : Traveling}
    {P₃ : Feet N 1} {e₁ : ι → Fin k → Packet 1} {n₁ m₁ : ι → ℕ}

lemma local_aux {F : ι → ℝ → Frame B k} {D : ι → ℝ → MatrixR k}
    (H : Controlled β U c R τ S₀ true δ F D d L L₀ A₁) : Local R τ A₁ L := by
  have he := H.traced.sys
  have ha := H.driven.paths
  refine ⟨?_,?_,?_,?_⟩
  · simp_rw [he]
    exact (ha.frame 0).val
  · simp_rw [he]
    exact (ha.inv 0).val
  · simp_rw [he]
    exact (ha.error 0).val
  · filter_upwards [H.patch.system_near H.setting,H.traced.near,R.pos] with i hs ht hi x hx
    have hv := hs.self_of_nhds
    dsimp only at hv
    have he' := he i
    unfold stream at he'
    rw [← he'] at hv
    have hh := ht.self_of_nhds.chart hv
    have hp : ‖x‖ < 3 * R.h i ^ L := by linarith [Real.rpow_pos_of_pos hi L]
    exact ⟨hh.presented.real _ hp,(hh.wave hp).2⟩

lemma Local.pull {κ : Type} {R' : Regime κ} {π : κ → ι}
    (H : Local R τ A₁ L) (ht : Tendsto π R'.l R.l) (he : ∀ i, R'.h i = R.h (π i)) :
    Local R' (τ ∘ π) (A₁ ∘ π) L := by
  refine ⟨RankOne.pull (σ := π) H.frame ht he,
    RankOne.pull (σ := π) H.inv ht he,
    RankOne.pull (σ := π) H.error ht he,?_⟩
  filter_upwards [ht.eventually H.wave] with i hi
  rw [he]
  exact hi

lemma uniform (D : EndGraph.Graph R ν₀ Y₀ β U P₃ L P A₁ e₁) :
    Local (boxes R P) Prod.snd (A₁ ∘ Prod.fst) L := by
  obtain ⟨_,_,_,_,_,C⟩ := D.control
  exact local_aux C

def TinyRoots (R : Regime ι) (T : ℝ) (A : ι → ChartData B k) :=
  ∀ K : ℝ, ∀ᶠ p : ℝ in atTop, ∀ᶠ i in R.l, ∀ t, |t| ≤ R.h i ^ p →
    ∀ x ∈ rootBall (A i).chart t (R.h i ^ T), ‖x‖ ≤ R.h i ^ K

lemma root_lift (D : EndGraph.Graph R ν₀ Y₀ β U P₃ L P A₁ e₁)
    (hr : TinyRoots R T' A₁) (K : ℝ) :
    ∀ᶠ p : ℝ in atTop, ∀ᶠ i in R.l, ∀ t, |t| ≤ R.h i ^ p →
      ∀ x ∈ rootBall (A₁ i).chart t (R.h i ^ T'),
        SupLE B.d ((A₁ i).chart.w t x) (R.h i ^ K) := by
  let R' := narrow R
  let S := fun i : ι × ℝ => rootBall (A₁ i.1).chart i.2 (R.h i.1 ^ T')
  have ha : Tendsto id R'.l (boxes R P).l := by
    intro s hs
    apply narrow_iff.mpr
    filter_upwards [eventually_gt_atTop P] with p hp
    exact smaller_window R hp hs
  have hx : Cost (RankOne.across R' S) true Prod.snd := fun J =>
    RankOne.over_iff.mpr (narrow_iff.mpr (hr J))
  have H := ((uniform D).pull (R' := R') ha (fun _ => rfl)).pull (R' := RankOne.across R' S) (RankOne.range_fst R' S) (fun _ => rfl)
  exact narrow_iff.mp (RankOne.over_iff.mp (H.tiny hx K))

end Corner.LayerMatch
