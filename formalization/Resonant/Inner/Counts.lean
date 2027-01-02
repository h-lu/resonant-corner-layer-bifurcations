module
public import Resonant.Inner.Classes

@[expose] public noncomputable section
namespace Corner.Inner
open Set Filter Topology Metric
open scoped Classical NNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 500000
open MeasureTheory TopologicalSpace Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Directional Prescription
open scoped RealInnerProductSpace
variable {N : ℕ} {B : Base N} {d : Data N} {D : Set (E N)} {U V : Family N}
  {v : Normal} {g φ : Field N} {χ : RealChart N} {M m i j k : ℕ}
  {H L T K P a b c r t h s γ p₀ d₀ J₂ β θ C ε ρ : ℝ} {ι : Type} {R : Regime ι}
  {p : Pulses N} {A₀ : Past N} {Ξ : ℕ → Controls → ScalarChart N}
  {W : Refs N} {Y : Set (Field N)} {w : Windows} {u : Code → Controls}
  {I J : ℕ → ℕ} {F : Code → ℕ → Chart N} {G : Code → Field N}

lemma gap_inside {z : Code} (hd : 0 < h) (hn : rad (center z j) (kind z j) h t < 0) :
    |t| ≤ 2*h := by
  have hc : |center z j| ≤ 1 := abs_le.mpr (z j).1.2
  have he : kind z j ≤ 1 := (z j).2.2.2
  have ht : |t-center z j*h| < h := by
    rw [← sq_lt_sq₀ (abs_nonneg _) hd.le,sq_abs]
    exact (sub_neg.mp hn).trans_le (mul_le_of_le_one_left (sq_nonneg _) he)
  calc
    _ = |(t-center z j*h)+center z j*h| := by rw [sub_add_cancel]
    _ ≤ _ := (abs_add_le ..).trans ((add_le_add ht.le (show |center z j*h| ≤ h by
      rw [abs_mul,abs_of_pos hd]
      exact mul_le_of_le_one_left hd.le hc)).trans_eq (two_mul h).symm)

lemma transport {P : ℝ → Prop} {f : ℝ → Field N}
    (he : ExactSlice d D b M 0 h P f)
    (h₁ : ∀ g, Layer d D a m θ h g → Layer d D b M 0 h g)
    (h₂ : ∀ g, Layer d D b M 0 h g → Layer d D a m θ h g) :
    ExactSlice d D a m θ h P f :=
  ⟨fun _ hx => h₂ _ (he.1 _ hx),fun g hg => he.2 g (h₁ _ hg)⟩

variable {α : ℝ} (q : Prescription.Selected d D U p α b M w J I u F)
include q

lemma selected_contained (he : contained p d D a m θ b M 0) (C : ℝ) :
    ∀ᶠ j in atTop, ∀ t : ℝ, |t| ≤ C*w.δ j → ∀ z g,
      Layer (p.dataAt d (u z)) D a m θ (timeH (w.H j) t) g →
      Layer (p.dataAt d (u z)) D w.B w.M 0 (timeH (w.H j) t) g := by
  filter_upwards [at_inner q.diagram.1 q.mono q.scales C he] with j hj t ht z g
  rw [q.scales,q.bound,q.order]
  exact hj t ht _ (q.box z) g

theorem exclude (he : contained p d D a m θ b M 0) :
    ExcludesGaps d D w (meanMap p d u) a m θ := by
  obtain ⟨hv,_,_,_,h⟩ := q.diagram
  filter_upwards [selected_contained q he 2] with j hj z t ht hn
  rintro ⟨g,hg⟩
  have hsmall := gap_inside (hv.2.2.2.2.2.1 j).1 hn
  have hs := ((h z j).2.1 _ ht).2.2.2.2.1
  obtain ⟨x,⟨hx,_⟩,_⟩ := hs.2 g (hj t hsmall z g hg)
  exact hn.not_ge ((sq_nonneg x).trans_eq hx)

theorem counts (he : contained p d D a m θ b M 0)
    (hl : contained p d D b M 0 a m θ) (C : ℝ) :
    InnerCounts d D w (meanMap p d u) F I a m θ C := by
  obtain ⟨hv,_,_,_,h⟩ := q.diagram
  filter_upwards [selected_contained q he C, at_inner hv q.mono q.scales C hl,
    inner_box hv C w.power] with j hj hk hs z t ht
  have hd := ((h z j).2.1 _ (ht.trans hs)).2.2.2.2
  refine ⟨transport hd.1 (hj t ht z) ?_,fun x hx => (hd.2 _ hx).1⟩
  rw [q.scales,q.bound,q.order]
  exact hk t ht _ (q.box z)

end Corner.Inner
