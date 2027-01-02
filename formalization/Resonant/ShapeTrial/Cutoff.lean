module
public import Resonant.ShapeTrial.Order

@[expose] public noncomputable section
namespace Corner.ShapeTrial
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeAmp ShapeFlow ShapePencil
open ShapeODE (Profile Sector Growing)
open Ripple (Limited radial radial_ground)
open ShapeZone (step momentum)
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {S : Scale}
  {a b h t x z r s c C ρ ε δ k : ℝ} {l m n j i : ℕ} {p : Plane}
  {F G U V : Profile} {m₀ : ℤ} {B : ShapeStrip.Block v P}
  {A : Terms} {e : Energy} {Z : Entries} {W : Powers}
  {L : ShapeAmp.Action} {i₀ j₀ : Axis} {α β : ℂ} {f g w u : Wave}
variable {D : Slab I} {q : Window D} {X Y : Window D → Wave} {d r₀ : Window D → ℂ}
variable {D₀ : Slab (interior B.K)} {X₀ : Window D₀ → Wave}

open ShapePeel (discrepancy sample)

def gate (B : ShapeStrip.Block v P) : ShapeOrder.Family :=
  fun q p => switch (B.Y q.1) q.2 p.1 - 1

def gap (B : ShapeStrip.Block v P) (S : Scale) (i j : Axis) (T : ℕ → Profile) (n : ℕ) :
    ShapeOrder.Family := fun q p =>
  Shear.normalized S (B.Y q.1) i j q.2 p - q.2 * sample T n q p

lemma multiply (hZ : ShapePeel.Expansion B Z) (hs : S.L.potential = v.lower)
    (hx : Bundle X₀) (n : ℕ) (i j : Axis) :
    Order (n+1) (fun q => coef (discrepancy B S i j (Z i j) n) q (X₀ q)) := by
  obtain ⟨m,L,hL,h⟩ := hZ.global_bound D₀.inside D₀.compact hs i j n
  obtain ⟨C,hC,g⟩ := hx.bound (m+2)
  refine ⟨L*C,by positivity,?_⟩
  filter_upwards [toward.eventually h] with q hh z x
  have ht := hh _ q.mem (z,x)
  have hg := g q z x
  rw [pow_add] at hg
  simp only [norm_mul,coef,Complex.norm_real,Real.norm_eq_abs]
  have hk := mul_le_mul_of_nonneg_left ht
    (show 0 ≤ (1+|z|)^2*‖X₀ q z x‖ from mul_nonneg (sq_nonneg _) (norm_nonneg _))
  have hp := q.pos
  dsimp only at hk
  linarith only [hk,mul_le_mul_of_nonneg_left hg (show 0 ≤ L*q.h^(n+1) by positivity)]

lemma cutoff (hx : Bundle X₀) (n : ℕ) :
    Order n (fun q => coef (gate B) q (X₀ q)) := by
  obtain ⟨C,hC,h⟩ := hx.exterior 2 n
  refine ⟨C,hC,?_⟩
  filter_upwards [h,toward.eventually Strip.log_pos] with q hh hr z x
  have hm := B.smooth (B.inside (interior_subset (D₀.inside q.mem)))
  obtain ⟨hs,hu,ht⟩ := hm.2.2.2.2.2.2.2.2.2.2.2.1 (z/Rlog q.h)
  simp only [coef,gate,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  rcases le_total |z| (Rlog q.h) with ha|ha
  · rw [switch,ht (by rw [abs_div,abs_of_pos hr,div_le_iff₀ hr,one_mul]; exact ha),
      sub_self,abs_zero,zero_mul,mul_zero]
    exact mul_nonneg hC.le (pow_nonneg q.pos.le n)
  have hb : |switch (B.Y q.ρ) q.h z - 1| ≤ 1 := abs_le.mpr (by unfold switch; constructor <;> linarith)
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hb)
    (sq_nonneg _)).trans (hh z x ha)

lemma entry (hZ : ShapePeel.Expansion B Z) (hs : S.L.potential = v.lower)
    (hx : Bundle X₀) (n : ℕ) (i j : Axis) :
    Order (n+1) (fun q => coef (gap B S i j (Z i j) n) q (X₀ q)) := by
  have h := cutoff (trunc_ok hZ.toTable hx i j n) n
  refine ((multiply hZ hs hx n i j).add h.shift).congr ?_
  intro q
  funext z x
  simp only [coef,gap,discrepancy,gate,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_one]
  ring

end Corner.ShapeTrial
