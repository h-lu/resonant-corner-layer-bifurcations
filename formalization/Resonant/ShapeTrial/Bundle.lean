module
public import Resonant.ShapeTrial.Window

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

inductive Bundle {I : Set ℝ} {D : Slab I} : (Window D → Wave) → Prop where
  | term {B : Plane → Wave} (ha : Amp I B) : Bundle (fun q => B q.p)
  | add {X Y : Window D → Wave} (hx : Bundle X) (hy : Bundle Y) : Bundle (fun q => X q + Y q)
  | scale {d : Window D → ℂ} {X : Window D → Wave} (hd : Limited d) (hx : Bundle X) :
      Bundle (fun q => d q • X q)

namespace Bundle

lemma zero : Bundle (fun _ : Window D => (0:Wave)) := term (Amp.zero I)

lemma rapid (hx : Bundle X) (q : Window D) : rapidWave (X q) := by
  induction hx with
  | term h => exact h.rapid q.hp
  | add _ _ a b => exact add_rapid a b
  | scale _ _ h => exact smul_rapid h _

lemma sub (hx : Bundle X) (hy : Bundle Y) : Bundle (fun q => X q - Y q) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using hx.add (scale (Limited.const (-1)) hy)

lemma act (hx : Bundle X) (hQ : ShapeFlow.Operator I L) : Bundle (fun q => L q.p (X q)) := by
  induction hx with
  | term h => exact .term (hQ.apply h)
  | add a b i j =>
    simp only [hQ.add _ (Window.hp _) (a.rapid _) (b.rapid _)]
    exact i.add j
  | scale hd a i =>
    simp only [hQ.scale _ (Window.hp _) (a.rapid _)]
    exact .scale hd i

lemma sum {ι : Type} (s : Finset ι) {a : ι → Window D → Wave}
    (ha : ∀ i ∈ s, Bundle (a i)) : Bundle (fun q => ∑ i ∈ s, a i q) := by
  induction s using Finset.induction_on with
  | empty => simpa using (zero (D := D))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (ha i (by simp)).add (ih fun j hj => ha j (Finset.mem_insert_of_mem hj))

lemma time_eval (n : ℕ) {a : ℕ → Window D → Wave} (ha : ∀ i, Bundle (a i)) :
    Bundle (fun q => Triangular.eval n (q.h:ℂ) (fun i => a i q)) :=
  sum _ (a := fun i q => (q.h:ℂ)^i • a i q) fun i _ => scale (time_limited i) (ha i)

lemma step_eval (n : ℕ) {a : ℕ → Window D → Wave} (ha : ∀ i, Bundle (a i)) :
    Bundle (fun q => Triangular.eval n (q.t:ℂ) (fun i => a i q)) :=
  sum _ (a := fun i q => (q.t:ℂ)^i • a i q) fun i _ => scale (step_limited i) (ha i)

end Bundle

end Corner.ShapeTrial
