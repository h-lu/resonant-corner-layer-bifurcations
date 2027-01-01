module
public import Resonant.Away.Estimates
public import Corner.Normal

@[expose] public noncomputable section
namespace Corner.Mixed
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Away
variable {ι Y Z W V : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {R : Regime ι} {τ : ι → Y} {n m k : ℕ} {b : Bool}
    {f g : ι → Y → Z} {P : (ι → Z) → Prop} {Q : (ι → W) → Prop}


/-- Directional derivatives with directions allowed to depend on the index. -/
def step (f : ι → Y → Z) (v : ι → Y) := fun i y => fderiv ℝ (f i) y (v i)

def Test (R : Regime ι) (τ : ι → Y) (P : (ι → Z) → Prop) :
    ℕ → (ι → Y → Z) → Prop
  | 0, f => P (fun i => f i (τ i))
  | n+1, f => P (fun i => f i (τ i)) ∧
      ∀ v, Cost R false v → Test R τ P n (step f v)

structure Run (R : Regime ι) (τ : ι → Y) (P : (ι → Z) → Prop) (n : ℕ)
    (f : ι → Y → Z) : Prop where
  reg : ∀ᶠ i in R.l, ContDiffAt ℝ ∞ (f i) (τ i)
  test : Test R τ P n f

abbrev Path (R : Regime ι) (τ : ι → Y) (b : Bool) (n : ℕ) (f : ι → Y → Z) :=
  Run R τ (Cost R b) n f

class Law (R : Regime ι) (P : (ι → Z) → Prop) : Prop where
  congr : ∀ {u v}, P u → v =ᶠ[R.l] u → P v
  zero : P (fun _ => 0)
  add : ∀ {u v}, P u → P v → P (fun i => u i + v i)
  sub : ∀ {u v}, P u → P v → P (fun i => u i - v i)
  smul : ∀ {u c}, P u → Cost R false c → P (fun i => (c i : ℝ) • u i)

instance : Law R (Cost (Y := Z) R b) :=
  ⟨fun h => h.congr,Cost.zero ..,fun h => h.add,fun h => h.sub,fun h => h.smul⟩

namespace Run

lemma val (h : Run R τ P n f) : P (fun i => f i (τ i)) := by
  cases n with
  | zero => exact h.test
  | succ => exact h.test.1

lemma next (h : Run R τ P (n+1) f) {v : ι → Y} (hv : Cost R false v) :
    Run R τ P n (step f v) :=
  ⟨h.reg.mono fun _ hi => (hi.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const,
    h.test.2 v hv⟩

lemma build (h : Run R τ P n f) (hs : ∀ v, Cost R false v → Run R τ P n (step f v)) :
    Run R τ P (n+1) f := ⟨h.reg,h.val,fun v hv => (hs v hv).test⟩

lemma down (h : Run R τ P (n+1) f) : Run R τ P n f := by
  induction n generalizing f with
  | zero => exact ⟨h.reg,h.val⟩
  | succ n ih => exact ⟨h.reg,h.val,fun _ hv => (ih (h.next hv)).test⟩

lemma change {P' : (ι → Z) → Prop} (h : Run R τ P n f)
    (hp : ∀ {u}, P u → P' u) : Run R τ P' n f := by
  induction n generalizing f with
  | zero => exact ⟨h.reg,hp h.val⟩
  | succ n ih => exact ⟨h.reg,hp h.val,fun _ hv => (ih (h.next hv)).test⟩

lemma bounded (h : Path R τ b n f) : Path R τ false n f :=
  h.change fun hv => hv.bounded

variable [Law R P]

lemma congr (h : Run R τ P n f) (he : ∀ᶠ i in R.l, g i =ᶠ[𝓝 (τ i)] f i) :
    Run R τ P n g := by
  have hr := (h.reg.and he).mono fun _ hi => hi.1.congr_of_eventuallyEq hi.2
  have hh : P (fun i => g i (τ i)) :=
    Law.congr (R := R) h.val (he.mono fun _ hi => hi.eq_of_nhds)
  induction n generalizing g f with
  | zero => exact ⟨hr,hh⟩
  | succ n ih =>
    refine ⟨hr,hh,fun v hv => ?_⟩
    have h' : ∀ᶠ i in R.l, step g v i =ᶠ[𝓝 (τ i)] step f v i :=
      he.mono fun _ hi => (eventually_eventually_nhds.mpr hi).mono fun _ h =>
        DFunLike.congr_fun (EventuallyEq.fderiv_eq h) _
    have ht := h.next hv
    exact (ih ht h' ((ht.reg.and h').mono fun _ hi => hi.1.congr_of_eventuallyEq hi.2)
      (Law.congr (R := R) ht.val (h'.mono fun _ hi => hi.eq_of_nhds))).test

end Run
end Corner.Mixed
