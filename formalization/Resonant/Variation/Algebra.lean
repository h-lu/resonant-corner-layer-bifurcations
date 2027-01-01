module
public import Resonant.Variation.Cauchy
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! A common derivative argument for two applications of the product
rule. On a single time window the property is continuity on a compact
contour with a local bound. Along the sequence it is a polynomial bound
on the value and its first variation. -/
@[expose] public noncomputable section
namespace Corner.Variation
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff NNReal Real ComplexConjugate
set_option autoImplicit false
variable {f : ℂ → ℂ} {x w : ℂ} {r R : ℝ}
variable {X : Type} {L : Filter X} {P : (X → ℂ) → Prop} {τ : X → ℝ}
  {u v : X → ℝ → ℂ} {n : ℕ}

structure Rules (L : Filter X) (P : (X → ℂ) → Prop) : Prop where
  congr : ∀ {f g : X → ℂ}, P f → f =ᶠ[L] g → P g
  const : ∀ c, P (fun _ => c)
  add : ∀ {f g : X → ℂ}, P f → P g → P (fun x => f x + g x)
  mul : ∀ {f g : X → ℂ}, P f → P g → P (fun x => f x * g x)

lemma Rules.sum (a : Rules L P) (s : Finset ℕ) {f : ℕ → X → ℂ}
    (hf : ∀ i ∈ s, P (f i)) : P (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction with
  | empty => simpa using a.const 0
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact a.add (hf i (Finset.mem_insert_self ..)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

def SmoothAt (L : Filter X) (τ : X → ℝ) (u : X → ℝ → ℂ) :=
  ∀ᶠ x in L, ContDiffAt ℝ ∞ (u x) (τ x)

def Level (P : (X → ℂ) → Prop) (τ : X → ℝ) (u : X → ℝ → ℂ) (k : ℕ) :=
  P (fun x => iteratedDeriv k (u x) (τ x))

structure Through (L : Filter X) (P : (X → ℂ) → Prop) (τ : X → ℝ)
    (u : X → ℝ → ℂ) (n : ℕ) : Prop where
  smooth : SmoothAt L τ u
  level : ∀ k, k ≤ n → Level P τ u k

structure Tower (L : Filter X) (P : (X → ℂ) → Prop) (τ : X → ℝ)
    (u : X → ℝ → ℂ) : Prop where
  smooth : SmoothAt L τ u
  level : ∀ k, Level P τ u k

lemma Tower.through (h : Tower L P τ u) (n) : Through L P τ u n :=
  ⟨h.smooth,fun k _ => h.level k⟩

lemma Tower.base (h : Tower L P τ u) : P (fun x => u x (τ x)) := by
  simpa [Level] using h.level 0

lemma Through.mul (a : Rules L P) (h : Through L P τ u n) (g : Through L P τ v n) :
    Through L P τ (fun x t => u x t * v x t) n := by
  refine ⟨(h.smooth.and g.smooth).mono fun _ hx => hx.1.mul hx.2,?_⟩
  intro k hk
  have hp (i) (hi : i ∈ Finset.range (k+1)) :
      P (fun x => (k.choose i : ℂ) * iteratedDeriv i (u x) (τ x) *
        iteratedDeriv (k-i) (v x) (τ x)) :=
    a.mul (a.mul (a.const _) (h.level i ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hk)))
      (g.level _ ((Nat.sub_le ..).trans hk))
  refine a.congr (a.sum _ hp) ?_
  filter_upwards [h.smooth,g.smooth] with x hx hy
  exact (iteratedDeriv_fun_mul (n := k) (hx.of_le (by simp)) (hy.of_le (by simp))).symm

lemma Through.const (a : Rules L P) {b : X → ℂ} (hb : P b) :
    Through L P τ (fun x _ => b x) n := by
  refine ⟨Eventually.of_forall (fun _ => contDiffAt_const),?_⟩
  intro k _
  by_cases hk : k = 0
  · simpa [Level,hk] using hb
  · simpa [Level,iteratedDeriv_const,hk] using a.const 0

namespace Tower

lemma const {b : X → ℂ} (hb : P b) (a : Rules L P) :
    Tower L P τ (fun x _ => b x) :=
  ⟨Eventually.of_forall (fun _ => contDiffAt_const),fun k => (Through.const a hb).level k le_rfl⟩

lemma mul (h : Tower L P τ u) (g : Tower L P τ v) (a : Rules L P) :
    Tower L P τ (fun x t => u x t * v x t) :=
  ⟨(h.smooth.and g.smooth).mono fun _ hx => hx.1.mul hx.2,
    fun k => (Through.mul a (h.through k) (g.through k)).level k le_rfl⟩

lemma add (h : Tower L P τ u) (g : Tower L P τ v) (a : Rules L P) :
    Tower L P τ (fun x t => u x t + v x t) := by
  refine ⟨(h.smooth.and g.smooth).mono fun _ hx => hx.1.add hx.2,fun k => ?_⟩
  refine a.congr (a.add (h.level k) (g.level k)) ?_
  filter_upwards [h.smooth,g.smooth] with x hx hy
  exact (iteratedDeriv_fun_add (n := k) (hx.of_le (by simp)) (hy.of_le (by simp))).symm

lemma derivative (h : Tower L P τ u) : Tower L P τ (fun x => deriv (u x)) := by
  refine ⟨h.smooth.mono fun _ hx => hx.derivWithin (by simp),fun k => ?_⟩
  simpa only [Level,iteratedDeriv_succ'] using h.level (k+1)

lemma inv (h : Tower L P τ u) (a : Rules L P) (hne : ∀ᶠ x in L, u x (τ x) ≠ 0)
    (hb : P (fun x => (u x (τ x))⁻¹)) : Tower L P τ (fun x t => (u x t)⁻¹) := by
  have hs : SmoothAt L τ (fun x t => (u x t)⁻¹) :=
    (h.smooth.and hne).mono fun _ hx => hx.1.inv hx.2
  refine ⟨hs,fun k => ?_⟩
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simpa [Level] using hb
    | succ k =>
      have ht : Through L P τ (fun x t => (u x t)⁻¹) k :=
        ⟨hs,fun i hi => ih i (Nat.lt_succ_of_le hi)⟩
      have hh := Through.mul a (Through.mul a (Through.mul a
        (Through.const (τ := τ) a (a.const (-1))) (h.derivative.through k)) ht) ht
      refine a.congr (hh.level k le_rfl) ?_
      filter_upwards [h.smooth,hne] with x hx h₀
      rw [iteratedDeriv_succ']
      refine EventuallyEq.iteratedDeriv_eq k ?_
      filter_upwards [hx.continuousAt.eventually_ne h₀,
        (hx.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by decide)] with t ht hd
      change -1 * deriv (u x) t * (u x t)⁻¹ * (u x t)⁻¹ = deriv ((u x)⁻¹) t
      rw [((hd.differentiableAt (by decide)).hasDerivAt.inv ht).deriv,div_eq_mul_inv,← inv_pow]
      ring

end Tower
end Corner.Variation
