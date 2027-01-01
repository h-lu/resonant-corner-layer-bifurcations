module
public import Resonant.ShapeFlow.Solve

@[expose] public noncomputable section
namespace Corner.ShapeFlow
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 460000
open ShapeODE (Profile Sector Growing Plane)
open ShapePulse (Light)
variable {v : Normal} {P : Revolution} {K I : Set ℝ}
  {a b h t x z r s c C ρ ε δ k : ℝ} {l m n j i : ℕ} {p q : Plane}
  {F G U V : Profile} {X Y : ℝ → Line} {m₀ m₁ : ℤ}
  {A B D W T : Plane → Wave} {d e : Plane → ℂ} {α β : ℂ} {f g w u : Wave}
open ShapeAmp Ripple
open Harmonics.Amplitude (color)
variable {L Q : Action} {W₁ T₁ : Plane → Wave}
open Finset
variable {Z : Powers} {Y₀ : Terms} {E₀ : Energy}

/-- Index zero of the operator list is the coefficient of h. The energy correction
at index i+1 multiplies h² (h/k)^i. -/
def higher (Z : Powers) (e : Energy) (i : ℕ) (p : Plane) (f : Wave) :=
  (mom p)^i • Z (i+1) p f - e (i+1) p • f

def reduced (Z : Powers) (e : Energy) : Powers
  | 0 => fun p f => mom p • Z 0 p f
  | i+1 => fun p f => mom p • mom p • higher Z e i p f

lemma mom_power (I : Set ℝ) (i : ℕ) : Scalar I (fun p => (mom p)^i) :=
  fun p hp => (reg I p hp).pow i

lemma higher_apply (hp : Operator I (Z (i+1))) (he : Scalar I (E₀ (i+1))) (ha : Amp I A) :
    Amp I (fun p => higher Z E₀ i p (A p)) :=
  (.scale (mom_power I i) (hp.apply ha) : Amp I _).sub (.scale he ha)

structure System (v : Normal) (I : Set ℝ) (Z : Powers) (D : Plane → Wave) : Prop where
  calibrated : Calibrated v
  lead : Initial v I (Z 0) D
  ops : ∀ i, Operator I (Z i)

structure Series (v : Normal) (I : Set ℝ) (Z : Powers) (A : Terms) (e : Energy) : Prop where
  amp : ∀ n, Amp I (A n)
  energy : ∀ n, Scalar I (e n)
  ground : A 0 = fun _ => Ripple.ground v
  first : e 0 = 0
  phase : ∀ n p, p ∈ Sector I → bracket (Ripple.ground v) (A (n+1) p) = target A n p
  equation : ∀ n p, p ∈ Sector I →
    radial v (A (n+1) p) + ∑ i ∈ range (n+1), reduced Z e i p (A (n-i) p) = 0

structure Stage (I : Set ℝ) where
  A : Terms
  e : Energy
  B : Plane → Wave
  amp : ∀ i, Amp I (A i)
  scalar : ∀ i, Scalar I (e i)
  incoming : Amp I B

namespace Stage

variable (s : Stage I)

def known (Z : Powers) (n : ℕ) : Plane → Wave :=
  ∑ i ∈ range n, fun p => higher Z s.e i p (s.A (n-i) p)

def forcing (v : Normal) (Z : Powers) (n : ℕ) : Plane → Wave :=
  -((fun p => Z 0 p (s.B p)) + s.known Z n +
    (fun p => (mom p)^n • Z (n+1) p (Ripple.ground v)))

lemma forcing_ok (H : System v I Z D) (n : ℕ) : Amp I (s.forcing v Z n) :=
  (((H.ops 0).apply s.incoming).add (Amp.sum (range n) fun i _ =>
    higher_apply (H.ops (i+1)) (s.scalar _) (s.amp (n-i)))).add
      (.scale (mom_power I n) ((H.ops (n+1)).apply (.base H.calibrated I))) |>.neg

structure Step (v : Normal) (Z : Powers) (n : ℕ) (s s' : Stage I) : Prop where
  same : ∀ i ≤ n, s'.A i = s.A i
  shifts : ∀ i ≤ n, s'.e i = s.e i
  preserve : ∀ p ∈ Sector I, radial v (s'.A (n+1) p) = mom p • radial v (s.B p)
  overlap : ∀ p ∈ Sector I, bracket (Ripple.ground v) (s'.A (n+1) p) = target s.A n p
  balance : ∀ p ∈ Sector I, radial v (s'.B p) + Z 0 p (s'.A (n+1) p) +
    mom p • (s.known Z n p + higher Z s'.e n p (Ripple.ground v)) = 0

end Stage

lemma Stage.step (s : Stage I) (H : System v I Z D) (n : ℕ) : ∃ s', Stage.Step v Z n s s' := by
  have ht := Amp.scale (reg I) s.incoming
  obtain ⟨T,W,d,hs,hh⟩ := H.lead.prescribe H.calibrated (s.forcing_ok H n) ht
    (regular_target s.amp H.lead.openSet n)
  let s' : Stage I :=
    ⟨Function.update s.A (n+1) ((fun p => mom p • s.B p)+T),Function.update s.e (n+1) d,W,
      fun i => by
        by_cases hi : i = n+1
        · rw [hi,Function.update_self]; exact ht.add hs.along
        rw [Function.update_of_ne hi]; exact s.amp _,
      fun i => by
        by_cases hi : i = n+1
        · rw [hi,Function.update_self]; exact hs.energy
        rw [Function.update_of_ne hi]; exact s.scalar _,hs.next⟩
  have ha : s'.A (n+1) = (fun p => mom p • s.B p)+T := Function.update_self ..
  have he : s'.e (n+1) = d := Function.update_self ..
  refine ⟨s',fun i hi => Function.update_of_ne (by omega : i ≠ n+1) ..,
    fun i hi => Function.update_of_ne (by omega : i ≠ n+1) ..,fun p hp => ?_,fun p hp => ?_,fun p hp => ?_⟩
  · rw [ha,Pi.add_apply,radial_add _ (ht.rapid hp) (hs.along.rapid hp),hs.free _ hp,
      add_zero,radial_scale v (s.incoming.rapid hp)]
  · rw [ha]; exact hh _ hp
  have h₁ := hs.equation p hp
  simp only [Stage.forcing,Pi.add_apply,Pi.neg_apply,smul_neg,smul_add] at h₁
  rw [ha,Pi.add_apply,higher,he,H.lead.add p hp (ht.rapid hp) (hs.along.rapid hp),
    H.lead.scale p hp (s.incoming.rapid hp),smul_add,smul_sub]
  have h₂ := eq_sub_of_add_eq (sub_eq_iff_eq_add.mp h₁)
  change radial v (W p) + _ + _ = 0
  rw [h₂]
  abel

end Corner.ShapeFlow
