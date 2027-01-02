module
public import Resonant.Control.Variation

@[expose] public noncomputable section
namespace Corner.Control
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 420000
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {F G : Controls → X} {A : Controls → X →L[ℝ] Y} {U : Controls → Y}
  {a b c C K L h : ℝ} {H : ℕ → ℝ} {n i : ℕ}
  {f g : ℕ → Controls → X} {u : ℕ → Controls → Y} {T : ℕ → Controls → X →L[ℝ] Y}

open Directional
abbrev Point := ℕ × ControlLine
def point (f : ℕ → Controls → X) (j : Point) := f j.1 j.2.1.val
def line (f : ℕ → Controls → X) (j : Point) (t : ℝ) := f j.1 (alongControl j.2 t)
def slope (f : ℕ → Controls → X) (j : Point) := deriv (line f j) 0

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma line_zero (f : ℕ → Controls → X) (j : Point) : line f j 0 = point f j := by
  simp only [line,alongControl,FiniteMean.move_zero,point]

lemma Poly.cost (hf : Poly H f) (hh : Down H) : Away.Cost (indexed hh ControlLine) false (point f) := by
  obtain ⟨a,C,hC,h⟩ := hf
  change Variation.Growth _ _ _
  refine ⟨C,hC,a,indexed_iff.mpr ?_⟩
  filter_upwards [h] with i hi j
  exact ⟨norm_nonneg _,(hi _ j.1.2).1⟩

lemma Poly.diff (hf : Poly H f) (hh : Down H) :
    ∀ᶠ j in (indexed hh ControlLine).l, HasDerivAt (line f j) (slope f j) 0 := by
  obtain ⟨_,_,_,h⟩ := hf
  apply indexed_iff.mpr
  filter_upwards [h] with i hi j
  obtain ⟨_,hv,_⟩ := (hi _ j.1.2).2 _ j.2.2
  exact hv.differentiableAt.hasDerivAt

lemma FlatDeriv.cost (hf : FlatDeriv H f) (hh : Down H) :
    Away.Cost (indexed hh ControlLine) true (slope f) := by
  change ∀ K : ℝ, ∀ᶠ j in (indexed hh ControlLine).l, ‖slope f j‖ ≤ H j.1 ^ K
  intro K
  obtain ⟨C,hC,h⟩ := hf (K+1)
  have ht : Tendsto (fun i => C*H i) atTop (𝓝 0) := by simpa using hh.2.2.const_mul C
  apply indexed_iff.mpr
  filter_upwards [h,ht.eventually (gt_mem_nhds zero_lt_one)] with i hi he j
  obtain ⟨v,hv,hb⟩ := hi _ _ j.1.2 j.2.2
  have hz : slope f (i,j) = v := hv.deriv
  rw [hz]
  rw [Real.rpow_add_one (hh.1 i).ne',mul_left_comm] at hb
  exact hb.trans (mul_le_of_le_one_right (Real.rpow_nonneg (hh.1 i).le _) he.le)

lemma Poly.flat (hf : Poly H f) (hh : Down H)
    (he : Away.Cost (indexed hh ControlLine) true (slope f)) : FlatDeriv H f := by
  change ∀ K : ℝ, ∀ᶠ j in (indexed hh ControlLine).l, ‖slope f j‖ ≤ H j.1 ^ K at he
  intro K
  refine ⟨1,one_pos,?_⟩
  filter_upwards [indexed_iff.mp ((hf.diff hh).and (he K))] with i hi r u hr hu
  rw [one_mul]
  exact ⟨_,hi (⟨r,hr⟩,⟨u,hu⟩) |>.1,hi (⟨r,hr⟩,⟨u,hu⟩) |>.2⟩



lemma Poly.zero_order (hc : 0 < C) (he : ∀ᶠ i in atTop, ∀ r, Box r →
    ‖f i r‖ ≤ C*(H i)^a) (hf : FlatDeriv H f) : Poly H f :=
  ⟨a,hf.rate ⟨C,hc,he⟩⟩

lemma Poly.app (ht : Poly H T) (hf : Poly H f) (hh : Down H) :
    Poly H (fun i r => T i r (f i r)) := by
  obtain ⟨_,h⟩ := ht
  obtain ⟨_,k⟩ := hf
  exact ⟨_,h.app k hh⟩

lemma Poly.bilin (hf : Poly H f) (hu : Poly H u) (hh : Down H) (L : X →L[ℝ] Y →L[ℝ] Z) :
    Poly H (fun i r => L (f i r) (u i r)) := by
  obtain ⟨_,h⟩ := hf
  obtain ⟨_,k⟩ := hu
  exact ⟨_,h.bilin k hh L⟩

lemma Poly.smul {g : ℕ → Controls → ℝ} (hf : Poly H f) (hg : Poly H g) (hh : Down H) :
    Poly H (fun i r => g i r • f i r) := hg.bilin hf hh (ContinuousLinearMap.lsmul ℝ ℝ)


end Corner.Control
