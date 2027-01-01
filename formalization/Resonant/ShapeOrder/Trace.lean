module
public import Resonant.ShapeOrder.Slots

@[expose] public noncomputable section
namespace Corner.ShapeOrder
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundForm
variable {B : Block v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}
variable {m₁ m₂ : ℕ} {κ : Bool} {e : ℝ}
variable {F G H J : Family}

/-- A single selector for the coefficient and its two logarithmic derivatives. -/
def trace (a : Option Bool) (F : Family) : Family :=
  match a with
  | none => F
  | some σ => dot σ F

lemma Rated.trace (hf : Rated K κ n F) (a : Option Bool) : Along K κ n (ShapeOrder.trace a F) := by
  cases a with
  | none => exact hf.val
  | some σ => exact hf.slope σ

lemma trace_signed (hf : Rated K false n F) (a : Option Bool) (i j : Axis) :
    ∀ᶠ y in tests K, trace a (signed i j F) y.1 y.2 = signed i j (trace a F) y.1 y.2 := by
  cases a with
  | none => exact Eventually.of_forall fun _ => rfl
  | some σ =>
    filter_upwards [hf.diff σ,hf.reverse.diff σ] with y hu hw
    exact (hu.add (hw.const_mul (parity i * parity j))).deriv

structure TraceBounds (K : Set ℝ) (k : ℕ) (i j : Axis) (F : Family) : Prop where
  val : Check K (order i j 1) k k F
  pure : (i = 2 ↔ j = 2) → Check K (order i j 2) k k (signed i j F)
  mixed : ¬ (i = 2 ↔ j = 2) → Check K (order i j 1) k k (angular F)

lemma Strong.traces (hf : Strong K i j F) (a : Option Bool) :
    ∀ᶠ k : ℕ in atTop, TraceBounds K k i j (trace a F) := by
  have hx := (hf.first.trace a).val.common
  by_cases he : i = 2 ↔ j = 2
  · have ht := (((hf.pure he).trace a).val.congr (trace_signed hf.first a i j)).common
    filter_upwards [hx,ht] with k hk hu
    exact ⟨hk,fun _ => hu,fun h => False.elim (h he)⟩
  filter_upwards [hx,(((hf.mixed he).trace a).slope rfl).common] with k hk hu
  exact ⟨hk,fun h => False.elim (he h),fun _ => hu⟩

lemma extend (hf : Check K (order i j n) k C F) (hc : 0 ≤ C) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ ∈ K, Slab h (F (ρ,h)) →
      Sized (F (ρ,h)) k (GroundForm.scale h (C*h^n) i j) := by
  filter_upwards [freq.mp hf,self_mem_nhdsWithin] with h ht hh ρ hr hs p
  rw [← slot_scale]
  by_cases hp : InBand h p
  · exact ht ρ hr p hp
  rw [hs.off p hp,abs_zero]
  exact mul_nonneg (mul_nonneg hc (pow_nonneg (le_of_lt hh) _)) (height_pos ..).le

lemma TraceBounds.global (hf : TraceBounds K k i j F) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ ∈ K, Slab h (F (ρ,h)) →
      Sized (F (ρ,h)) k (GroundForm.scale h (k*h) i j) ∧ Tested h k k i j (F (ρ,h)) := by
  have hx := extend hf.val (Nat.cast_nonneg _)
  simp only [pow_one] at hx
  by_cases he : i = 2 ↔ j = 2
  · filter_upwards [hx,extend (hf.pure he) (Nat.cast_nonneg _)] with h hu ht ρ hr hs
    exact ⟨hu ρ hr hs,fun _ => ht ρ hr (even_slab hs _ _),
      fun hi hj => False.elim (hi (he.mpr hj)),fun hi hj => False.elim (hj (he.mp hi))⟩
  have ht := extend (hf.mixed he) (Nat.cast_nonneg _)
  simp only [pow_one] at ht
  filter_upwards [hx,ht] with h hu ht ρ hr hs
  have ha := ht ρ hr (tangential hs)
  exact ⟨hu ρ hr hs,fun h => False.elim (he h),fun _ _ => ha,fun _ _ => ha⟩

end Corner.ShapeOrder
