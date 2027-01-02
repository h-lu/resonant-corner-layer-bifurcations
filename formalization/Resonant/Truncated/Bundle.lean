module
public import Resonant.Triangular.Eval

@[expose] public noncomputable section
namespace Corner.Truncated
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open Harmonics Ripple Pencil TransportFlow
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {Z : Peel.Entries} {A : RaySeries.Terms} {e : RaySeries.Shifts} {P : RaySeries.Powers}
  {B D : ℝ → Wave} {Q : Action} {i j n m l : ℕ} {h k C b t a z x : ℝ}
  {f g u w : Wave} {q : Window v M} {X Y : Window v M → Wave}
  {d r : Window v M → ℂ} {I J : Axis} {α β : ℂ}


lemma powers_bounded (n : ℕ) : Limited (fun q : Window v M => (q.h:ℂ)^n) := by
  refine ⟨1,one_pos,fun q => ?_⟩
  rw [norm_pow,Complex.norm_real,Real.norm_of_nonneg q.pos.le]
  exact pow_le_one₀ q.pos.le q.small

inductive Bundle {v : Normal} {M : Cylinder} : (Window v M → Wave) → Prop where
  | term {B : ℝ → Wave} (ha : Amplitude B) : Bundle (fun q => B q.k)
  | add {X Y : Window v M → Wave} (hx : Bundle X) (hy : Bundle Y) : Bundle (fun q => X q + Y q)
  | scale {d : Window v M → ℂ} {X : Window v M → Wave} (hd : Limited d) (hx : Bundle X) :
      Bundle (fun q => d q • X q)

namespace Bundle

lemma zero : Bundle (fun _ : Window v M => (0:Wave)) := term Amplitude.zero

lemma rapid (hx : Bundle X) (q : Window v M) : rapidWave (X q) := by
  induction hx with
  | term h => exact h.rapid _
  | add _ _ a b => exact add_rapid a b
  | scale _ _ h => exact smul_rapid h _

lemma finite (hx : Bundle X) (hv : Calibrated v) : FiniteWaves X := by
  induction hx with
  | term h => exact h.finite (Passage.pos_low hv.2.2.2.2.1) Window.band
  | add _ _ a b => exact a.add b
  | scale hd _ a => exact .scale hd a

lemma sub (hx : Bundle X) (hy : Bundle Y) : Bundle (fun q => X q - Y q) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using hx.add (scale (Limited.const (-1)) hy)

lemma act (hx : Bundle X) (hQ : Operator Q) : Bundle (fun q => Q q.k (X q)) := by
  induction hx with
  | term h => exact .term (hQ.apply h)
  | add a b i j =>
    simp only [hQ.add (a.rapid _) (b.rapid _)]
    exact i.add j
  | scale hd a i =>
    simp only [hQ.scale (a.rapid _)]
    exact .scale hd i

lemma sum {ι : Type} (s : Finset ι) {a : ι → Window v M → Wave}
    (ha : ∀ i ∈ s, Bundle (a i)) : Bundle (fun q => ∑ i ∈ s, a i q) := by
  induction s using Finset.induction_on with
  | empty => simpa using (zero (v := v) (M := M))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (ha i (by simp)).add (ih fun j hj => ha j (Finset.mem_insert_of_mem hj))

lemma eval (n : ℕ) {a : ℕ → Window v M → Wave} (ha : ∀ i, Bundle (a i)) :
    Bundle (fun q => Triangular.eval n (q.h:ℂ) (fun i => a i q)) :=
  sum _ (a := fun i q => (q.h:ℂ)^i • a i q) fun i _ => scale (powers_bounded i) (ha i)

end Bundle


end Corner.Truncated
