module
public import Resonant.ShapeTrial.Decay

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

lemma Bundle.diagonal {a : ℕ → ℕ → Window D → Wave} (ha : ∀ i j, Bundle (a i j)) (n : ℕ) :
    Bundle (fun q => Triangular.diagonal (fun i j => a i j q) n) :=
  sum _ (a := fun i => a i (n-i)) fun _ _ => ha _ _

lemma Bundle.high {a : ℕ → ℕ → Window D → Wave} (ha : ∀ i j, Bundle (a i j)) (n : ℕ) :
    Bundle (fun q => Triangular.high n (q.t:ℂ) (fun i j => a i j q)) := by
  let b := fun i j (q : Window D) => if n ≤ i+j then (q.t:ℂ)^(i+j-n) • a i j q else 0
  have hb (i j) : Bundle (b i j) := by
    by_cases ht : n ≤ i+j
    · unfold b
      simp only [ite_eq_left ht]
      exact .scale (step_limited _) (ha i j)
    simpa only [b,ite_eq_right ht] using (Bundle.zero (D := D))
  exact sum _ (a := fun i q => ∑ j ∈ Finset.range n, b i j q) fun i _ =>
    sum _ (a := b i) fun _ _ => hb _ _



lemma op_linear (hL : ShapeFlow.Operator I L) (hp : p ∈ Sector I) : Truncated.Linear (L p) :=
  ⟨fun hf hg => hL.add p hp hf hg, fun hf => hL.scale p hp hf⟩

def partialWave (A : Terms) (n : ℕ) (q : Window D) :=
  Triangular.eval n (q.t:ℂ) (fun i => A i q.p)

def applied (W : Powers) (n : ℕ) (q : Window D) (f : Wave) :=
  Triangular.eval n (q.t:ℂ) (fun i => W i q.p f)

def product (W : Powers) (A : Terms) (q : Window D) (i j : ℕ) :=
  W i q.p (A j q.p)

def leftover (W : Powers) (A : Terms) (n : ℕ) (q : Window D) :=
  Triangular.diagonal (product W A q) n +
    (q.t:ℂ) • Triangular.high (n+1) (q.t:ℂ) (product W A q)

lemma amp (ha : ∀ i, Amp I (A i)) (n : ℕ) :
    Bundle (D := D) (partialWave A n) :=
  Bundle.step_eval n (a := fun i (q : Window D) => A i q.p) fun i => .term (ha i)

lemma apply_ok (hp : ∀ i, ShapeFlow.Operator I (W i)) (hx : Bundle X) (n : ℕ) :
    Bundle (fun q => applied W n q (X q)) :=
  Bundle.step_eval n (a := fun i q => W i q.p (X q)) fun i => hx.act (hp i)

lemma leftover_ok (hp : ∀ i, ShapeFlow.Operator I (W i)) (ha : ∀ i, Amp I (A i)) (n : ℕ) :
    Bundle (D := D) (leftover W A n) := by
  let a := fun i j (q : Window D) => product W A q i j
  have hh (i j) : Bundle (a i j) := .term ((hp i).apply (ha j))
  exact (Bundle.diagonal hh n).add (.scale step_bound (Bundle.high hh (n+1)))

lemma apply_eval (hp : ∀ i, ShapeFlow.Operator I (W i)) (ha : ∀ i, Amp I (A i))
    (n : ℕ) (q : Window D) :
    applied W n q (partialWave A n q) =
      Triangular.eval n (q.t:ℂ) (Triangular.diagonal (product W A q)) +
      (q.t:ℂ)^n • Triangular.high n (q.t:ℂ) (product W A q) := by
  rw [← Triangular.compose]
  unfold applied partialWave
  simp only [(op_linear (hp _) q.hp).eval (F := fun i => A i q.p)
    (fun i => (ha i).rapid q.hp)]
  rfl

end Corner.ShapeTrial
