module
public import Resonant.Means.Class
public import Resonant.Common.Roots
public import Resonant.Branches.Scalar

@[expose] public noncomputable section
namespace Corner.Means
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Nonlinear Folds Reduce Away Locality
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {B B' : Base N} {x y z : E N} {D Ω T : Set (E N)} {U V F G : Family N}
  {v : Normal} {p q u w f g φ ψ : Field N} {i j k n M : ℕ} {a b c h r s t L A C θ : ℝ}
  {ι : Type} {R : Regime ι} {S : Set ℝ} {H : ℕ → ℝ} {I : ℕ → ℕ}


open Isolate RankOne Turning
variable {K T₀ m β δ q₀ y₀ : ℝ} {W : ℝ × ℝ → Field N}

lemma enlarge (hf : Layer d D C M θ h f) (he : C ≤ b) :
    Layer d D b M θ h f := by
  obtain ⟨hl,⟨hs,hc,ho,h₁,h₂⟩,hp⟩ := hf
  exact ⟨hl,⟨hs,hc.trans_le he,ho,fun y hy r hr j hj => (h₁ y hy r hr j hj).trans
    (mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hs.1.le _)),h₂⟩,hp⟩

lemma small_lift (hl : Turning.Local B U j h L A c K T₀ q₀ β s F W)
    (ht : |t| ≤ h^s) (hg : SmallRoot B U j h K m t)
    (hy : y₀^2 = -(localChart B U j h K F W).m t) :
    SupLE B.d ((localChart B U j h K F W).u t y₀ - U (timeH h t)) ((timeH h t)^(1+m)) := by
  have hx := hl.root_x (ht.trans hl.room.le) hy
  have hw := hl.data.graph (ht.trans hl.room.le) hx.1.le
  have hp := hw.sec.reg.pos
  intro z hz
  let x := inverseY B U j h (h^K) t y₀
  change |(lift U (timeH h t) (field W h t x) - U (timeH h t)) z| ≤ _
  rw [lift,add_sub_cancel_left,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hp,
    Real.rpow_add hp,Real.rpow_one,hw.rep ⟨z,hz⟩,← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((ContinuousMap.norm_coe_le_norm _ _).trans (hg y₀ hy)) hp.le

lemma exact_slice (hl : Turning.Local B U j h L A c K T₀ q₀ β s F W)
    (ht : |t| ≤ h^s) (hc : Covers B D U j b M 0 h K T₀ m t)
    (hg : SmallRoot B U j h K ((M:ℝ)+1) t) (he : C ≤ b)
    (hw : Within B.d D U C M (timeH h t)) :
    let χ := localChart B U j h K F W
    ExactSlice B.d D C M 0 (timeH h t) (fun X => X^2 = -χ.m t) (χ.u t) :=
  ⟨fun _ hy => hw _ (hl.solves (ht.trans hl.room.le) hy) (small_lift hl ht hg hy),
    fun u hu => (hl.slice ht hc).2 u (enlarge hu he)⟩

def Ready (Z : Common.Stage B) (h K T₀ m t : ℝ) (M : ℕ) :=
  Captures Z.base Z.ref Z.j h K T₀ m t ∧
  SmallRoot Z.base Z.ref Z.j h K (m₀ M 0) t ∧
  SmallRoot Z.base Z.ref Z.j h K ((M:ℝ)+1) t ∧
    (timeH h t)^(m+1) ≤ h^m

lemma ready {Z : ι → Common.Stage B} (hc : Common.ControlAt R Z K) (hs : Common.SizeAt R Z K)
    (hm : 4*K < m) (hT : T₀ < m) (M : ℕ) :
    ∀ᶠ i in (narrow R).l, Ready (Z i.1) (R.h i.1) K T₀ m i.2 M := by
  filter_upwards [Common.capture hs hm hT,Common.small_roots hc hs (m₀ M 0),
    Common.small_roots hc hs ((M:ℝ)+1),Common.compare R m] with i h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,h₃,h₄.2⟩

end Corner.Means
