module
public import Resonant.ShapeODE.Periodic

@[expose] public noncomputable section
namespace Corner.ShapeODE
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {v : Normal} {M : Cylinder} {P : Revolution} {Y : ℝ → Cylinder}
  {F G U : (ℝ × ℝ) → Line} {f g : Line} {a b x h c r s u t C B ε δ ρ η : ℝ}
  {n m j i : ℕ} {K : Set ℝ} {W : ShapeJets} {p : ℝ × ℝ}
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open NormalODE ShapeAngle
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {O : Set X} {H J : X → Line} {b₀ b₁ : X → ℝ} {m₀ m₁ : ℤ}
  {V : Line}

namespace Growing

lemma zero (K : Set ℝ) (m : ℤ) : Growing K m 0 :=
  ⟨fun _ _ => Symbol.zero _ _ _,fun _ _ _ => rfl⟩

lemma mono (h : Growing K m₀ F) (hm : m₀ ≤ m₁) : Growing K m₁ F :=
  ⟨h.both.mono hm,h.periodic⟩

lemma congr (h : Growing K m₀ F) (ho : IsOpen K) (he : ∀ p ∈ Sector K, ∀ s, G p s = F p s) :
    Growing K m₀ G := by
  have hh : EqOn G F (Sector K) := fun _ hp => funext (he _ hp)
  refine ⟨h.both.congr (opened ho) hh,fun ρ hr x => ?_⟩
  exact (hh (show (ρ,x+period) ∈ Sector K from ⟨hr,trivial⟩)).trans
    ((h.periodic ρ hr x).trans (hh (show (ρ,x) ∈ Sector K from ⟨hr,trivial⟩)).symm)

lemma fixed {A : ℝ → Line} (ha : SmoothPeriodic K A) :
    Growing K 0 (coeff (Function.uncurry A)) := by
  refine ⟨?_,fun ρ hr x => funext fun _ => (ha ρ hr).1 x⟩
  intro σ _ j
  cases j with
  | zero => rw [rd_zero, Nat.cast_zero,sub_zero]; exact coefficient fun _ hx => (ha _ hx.1).2 _
  | succ j =>
    rw [show rd (coeff (Function.uncurry A)) (j+1) = 0 by
      ext x t
      rw [rd,iteratedDeriv_succ',show deriv (coeff (Function.uncurry A) x) = 0 from
        funext fun _ => deriv_const _ _]
      simp]
    exact NormalODE.zero _ _ _

lemma constant (K : Set ℝ) (a : ℝ) : Growing K 0 (fun _ _ => a) :=
  fixed (A := fun _ _ => a) (fun _ _ => ⟨fun _ => rfl,fun _ => contDiffAt_const⟩)

lemma monomial (ho : IsOpen K) (j : ℕ) : Growing K j (fun _ s => s^j) := by
  have ht : Both (Sector K) 1 (fun _ s => s) := by
    intro σ hσ
    refine ((cap_symbol (Sector K) hσ 1).by_coeff (p := fun _ => σ)
      (fun _ _ => contDiffAt_const) (opened ho)).agree (opened ho) hσ
      (fun _ _ _ => contDiffAt_snd) ?_
    filter_upwards [eventually_gt_atTop (2:ℝ)] with t hw x _
    simp [coeff,cap,Side.twice hσ,step_high _ hw.le]
  induction j with
  | zero => simpa only [Nat.cast_zero,pow_zero] using constant K 1
  | succ j ih =>
    simp only [pow_succ,Nat.cast_succ]
    exact ⟨ih.both.mul ht (opened ho),fun _ _ _ => rfl⟩

lemma add (h : Growing K m₀ F) (g : Growing K m₀ G) (ho : IsOpen K) :
    Growing K m₀ (F+G) := ⟨h.both.plus g.both (opened ho),fun r hr x => by
  simp only [Pi.add_apply,h.periodic r hr,g.periodic r hr]⟩

lemma sub (h : Growing K m₀ F) (g : Growing K m₀ G) (ho : IsOpen K) :
    Growing K m₀ (F-G) := ⟨h.both.minus g.both (opened ho),fun r hr x => by
  simp only [Pi.sub_apply,h.periodic r hr,g.periodic r hr]⟩

lemma mul (h : Growing K m₀ F) (g : Growing K m₁ G) (ho : IsOpen K) :
    Growing K (m₀+m₁) (F*G) := ⟨h.both.mul g.both (opened ho),fun r hr x => by
  simp only [Pi.mul_apply,h.periodic r hr,g.periodic r hr]⟩

lemma scale_by (h : Growing K m₀ F) (ho : IsOpen K) (a : ℝ) :
    Growing K m₀ (fun p s => a * F p s) := by
  have he := (constant K a).mul h ho
  rw [zero_add] at he
  exact he

lemma sum {I : Type} {S : Finset I} {f : I → Profile} (ho : IsOpen K)
    (hh : ∀ i ∈ S, Growing K m₀ (f i)) : Growing K m₀ (∑ i ∈ S, f i) := by
  refine ⟨fun _ hs => Symbol.sum (opened ho) fun i hi => (hh i hi).both _ hs,fun r hr x => ?_⟩
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i hi => (hh i hi).periodic r hr x

end Growing

end Corner.ShapeODE
