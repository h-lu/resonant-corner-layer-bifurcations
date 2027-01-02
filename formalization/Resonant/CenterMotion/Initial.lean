module
public import Resonant.CenterMotion.Wide

@[expose] public noncomputable section
namespace Corner.CenterMotion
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
open RayEnergy
open JetEnergy
variable {r₀ : ℕ} {𝓜 : Fin r₀ → Cylinder} {𝓔 : Fin k → Packet r₀} {ν₀ : Normal}
open Crossing Up
open StaticFrames Coverage
variable {D : Set (E N)} {P₀ : Feet N r₀} {α θ : ι → ℝ} {e₀ : ι → Fin k → Packet r₀} {b₀ : ι → Fin k → Field N} {S : ℝ}
open BandTransfer ReverseTransfer LogBounds DirectTransfer
variable {l₀ : ι → Fin k → ℝ} {f₀ : ι → Fin k → Field N}
    {v₀ p₀ : ι → Fin k → X B} {ℓ : ι → ℝ}
    {F₀ : ι → Frame B m} {M₀ : ι → MatrixR m} {Ξ₀ : ι → Fin k → E m}
variable {d x' : Fin k → E k} {d₀ x₀ : ι → Fin k → E k} {l : Fin k → ℝ}
variable {g₀ : ι → Fin k → Field N}

open FrameMatch
variable {Y₀ : Cylinder} {L₁ : Corner.Levels} {ψ : Traveling} {n₁ m₁ : ι → ℕ}
  {P₃ : Feet N 1} {k₁ : ι → Cluster.Levels k}

lemma Wide.inside (H : Wide β U c h a k) (ha : 0 < a)
    (he : WMode B.d U β.field c h μ f) (hm : μ ∈ Icc (-a) a) : |μ| ≤ a/4 :=
  (H.2 _ _ he).resolve_right (by linarith [abs_le.mpr hm])

lemma Wide.initial (H : Wide β U c h a k) (ht : Crossing.At B U h) (hc : 0 < c h)
    (ha : 0 < a) :
    ∃ T : Frame B k, ∃ D l, Initial β h (ref B U h) T D l a ∧
      Initial β h (ref B U h) T D l (2*a) := by
  obtain ⟨A⟩ := Cluster.spectrum β ht.pos ht.field
  rw [← A.ref_eq ht]
  obtain ⟨M⟩ := band_of_count A bddAbove_Icc hc H.1
  have hg (i : ℕ) (hh : A.val i ∉ Icc (-a) a) : 2*a ≤ |A.val i| := by
    obtain ⟨f,hf⟩ := A.normalized hc i
    exact (H.2 _ _ hf).resolve_left (fun hh' => hh (abs_le.mp (by linarith)))
  have hi (j) : |A.val (M.ix j)| ≤ a/4 := by
    obtain ⟨f,hf⟩ := A.normalized hc (M.ix j)
    exact H.inside ha hf (M.mem j)
  have hm : ‖M.block‖ ≤ a/4 := by
    apply Cluster.block_bound (by positivity)
    intro x j
    rw [M.block_apply,abs_mul]
    exact mul_le_mul_of_nonneg_right (hi j) (abs_nonneg _)
  have hu (b : ℝ) (hb : b ∈ Icc a (2*a)) :
      Initial β h A.base M.put M.block (fun j => A.val (M.ix j)) b := by
    have hp := ha.trans_le hb.1
    refine ⟨M.center (half_pos hp) ?_,M.spans.gap M.invariant hp ?_,
      hm.trans (by linarith [hb.1]),fun j => (hi j).trans (by linarith [hb.1])⟩
    · intro i hx
      have h := hg i hx
      refine ⟨by linarith [hb.2],fun μ hμ => ?_⟩
      linarith [abs_le.mpr hμ,abs_sub_abs_le_abs_sub (A.val i) μ,hb.2]
    · intro i hx
      rw [sub_zero]
      exact hb.2.trans (hg i hx)
  exact ⟨_,_,_,hu a ⟨le_rfl,by linarith⟩,hu (2*a) ⟨by linarith,le_rfl⟩⟩

lemma seeds (E : Setting β U c) (hh : ∀ᶠ i in R.l, Wide β U c (R.h i) (radius R L i) k) :
    ∃ F : ι → Frame B k, ∃ M l, Seeds β U R F M l L ∧
      ∀ᶠ i in R.l, Initial β (R.h i) (Cluster.base B U R i) (F i) (M i) (l i) (2*radius R L i) := by
  have he := hh.and ((E.regular R).and ((E.positive R).and R.pos))
  obtain ⟨F,M,l,hi⟩ := Cluster.eventually_choose (he.mono fun _ h =>
    h.1.initial h.2.1 h.2.2.1 (Real.rpow_pos_of_pos h.2.2.2 L))
  have hu := hi.mono fun _ h => h.1
  refine ⟨F,M,l,⟨hu,hu.mono fun _ h => h.center,E.scale R,fun j => ?_,loss_half R L⟩,
    hi.mono fun _ h => h.2⟩
  exact Cost.of_le (Rate.power R L) (hu.mono fun i h => by
    rw [Real.norm_eq_abs]
    exact (h.bound j).trans (div_le_self h.gap.margin.le (by norm_num)))

end Corner.CenterMotion
