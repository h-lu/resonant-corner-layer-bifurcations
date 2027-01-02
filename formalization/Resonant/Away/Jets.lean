module
public import Resonant.Away.Estimates
public import Resonant.Smooth.Curve

@[expose] public noncomputable section
namespace Corner.Away
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Physical Nonlinear Folds Up
variable {ι : Type} {R : Regime ι} {n k : ℕ} {b : Bool} {B : Base N}
    {u v w f g : ι → X B} {c : ι → ℝ}


/-- Bounds on the spatial derivatives in the same Banach models used
for the Neumann regularity theorem. -/
def Jets (R : Regime ι) (b : Bool) : ℕ → (ι → X B) → Prop
  | 0,u => Cost R b u
  | n+1,u => Cost R b u ∧ ∃ p : Fin N → ι → X B,
    (∀ᶠ i in R.l, Grad (u i) (fun j => p j i)) ∧ ∀ j, Jets R b n (p j)

lemma Jets.value (h : Jets R b n u) : Cost R b u := by
  cases n with
  | zero => exact h
  | succ => exact h.1

lemma Jets.down (h : Jets R b (n+1) u) : Jets R b n u := by
  induction n generalizing u with
  | zero => exact h.value
  | succ n ih =>
    obtain ⟨h,p,hp,hq⟩ := h
    exact ⟨h,p,hp,fun j => ih (hq j)⟩

lemma Jets.congr (h : Jets R b n u) (he : v =ᶠ[R.l] u) : Jets R b n v := by
  cases n with
  | zero => exact h.value.congr he
  | succ =>
    obtain ⟨h,p,hp,hq⟩ := h
    exact ⟨h.congr he,p,(he.and hp).mono fun _ hi => hi.1.symm ▸ hi.2,hq⟩

lemma Jets.bounded (h : Jets R b n u) : Jets R false n u := by
  induction n generalizing u with
  | zero => exact h.value.bounded
  | succ n ih =>
    obtain ⟨h,p,hp,hq⟩ := h
    exact ⟨h.bounded,p,hp,fun j => ih (hq j)⟩

lemma Jets.add (h : Jets R b n u) (g : Jets R b n v) : Jets R b n (fun i => u i + v i) := by
  induction n generalizing u v with
  | zero => exact h.value.add g.value
  | succ n ih =>
    obtain ⟨h,p,hp,hq⟩ := h
    obtain ⟨g,q,hr,hs⟩ := g
    exact ⟨h.add g,fun j i => p j i + q j i,(hp.and hr).mono fun _ hi =>
      hi.1.add hi.2,fun j => ih (hq j) (hs j)⟩

lemma Jets.sub (h : Jets R b n u) (g : Jets R b n v) : Jets R b n (fun i => u i - v i) := by
  induction n generalizing u v with
  | zero => exact h.value.sub g.value
  | succ n ih =>
    obtain ⟨h,p,hp,hq⟩ := h
    obtain ⟨g,q,hr,hs⟩ := g
    exact ⟨h.sub g,fun j i => p j i - q j i,(hp.and hr).mono fun _ hi =>
      hi.1.sub hi.2,fun j => ih (hq j) (hs j)⟩

lemma Jets.smul (h : Jets R b n u) (hc : Cost R false c) :
    Jets R b n (fun i => c i • u i) := by
  induction n generalizing u with
  | zero => exact h.value.smul hc
  | succ n ih =>
    obtain ⟨h,p,hp,hq⟩ := h
    exact ⟨h.smul hc,fun j i => c i • p j i,hp.mono fun i hi =>
      hi.smul (c i),fun j => ih (hq j)⟩

lemma Jets.mul (h : Jets R b n u) (g : Jets R false n v) :
    Jets R b n (fun i => u i * v i) := by
  induction n generalizing u v with
  | zero => exact h.value.mul g.value
  | succ n ih =>
    have h₁ := h.down
    have h₂ := g.down
    obtain ⟨h,p,hp,hq⟩ := h
    obtain ⟨g,q,hr,hs⟩ := g
    exact ⟨h.mul g,fun j i => p j i * v i + u i * q j i,(hp.and hr).mono fun _ hi =>
      hi.1.mul hi.2,fun j => (ih (hq j) h₂).add (ih h₁ (hs j))⟩

lemma Jets.const (R : Regime ι) {v : X B} (h : Up.Regular B n v) :
    Jets R false n (fun _ => v) := by
  induction n generalizing v with
  | zero => exact Cost.const ..
  | succ n ih =>
    obtain ⟨p,hp,hq⟩ := h
    exact ⟨Cost.const _ _,fun j _ => p j,Eventually.of_forall fun _ => hp,fun j => ih (hq j)⟩

end Corner.Away
