module
public import Resonant.ShapeAmp.Pairing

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

def link (p : Plane) : ℂ := 2*Complex.I*p.1
def mom (p : Plane) : ℂ := p.2

lemma reg (I : Set ℝ) : Scalar I mom := Scalar.frequency I
lemma link_smooth (I : Set ℝ) : Scalar I link := (Scalar.const _).mul (.rho I)

structure Operator (I : Set ℝ) (L : Action) : Prop where
  add : ∀ p ∈ Sector I, ∀ {f g : Wave}, rapidWave f → rapidWave g → L p (f+g) = L p f + L p g
  scale : ∀ p ∈ Sector I, ∀ {f : Wave}, rapidWave f → ∀ α : ℂ, L p (α • f) = α • L p f
  apply : ∀ {A}, Amp I A → Amp I (fun p => L p (A p))

lemma Operator.zero (hl : Operator I L) (hp : p ∈ Sector I) : L p 0 = 0 := by
  simpa using hl.scale p hp zero_rapid 0

structure Initial (v : Normal) (I : Set ℝ) (L : Action) (D : Plane → Wave) : Prop
    extends Operator I L where
  openSet : IsOpen I
  pos : ∀ ρ ∈ I, 0 < ρ
  seed : Amp I D
  cancel : ∀ p ∈ Sector I, radial v (D p) + L p (Ripple.ground v) = 0
  shift : ∀ p ∈ Sector I, ∀ r : Line, Envelope.Smooth r →
    L p (Ripple.ground v * color r) =
      L p (Ripple.ground v) * color r -
        link p • mom p • (Ripple.ground v * color (deriv r))

lemma Initial.nonzero (H : Initial v I L D) (hp : p ∈ Sector I) : link p ≠ 0 := by
  simp [link,(H.pos _ hp.1).ne',Complex.I_ne_zero]

/-- After extracting k from the next normal correction, the first-order
transport equation can be solved with no division by k. -/
structure Solves (v : Normal) (I : Set ℝ) (L : Action)
    (A T W : Plane → Wave) (d : Plane → ℂ) : Prop where
  along : Amp I T
  next : Amp I W
  energy : Scalar I d
  free : ∀ p ∈ Sector I, radial v (T p) = 0
  equation : ∀ p ∈ Sector I, radial v (W p) + L p (T p) -
    mom p • d p • Ripple.ground v = mom p • A p

lemma Solves.add (hl : Operator I L) (h₁ : Solves v I L A T W d)
    (h₂ : Solves v I L B T₁ W₁ e) : Solves v I L (A+B) (T+T₁) (W+W₁) (d+e) := by
  refine ⟨h₁.along.add h₂.along,h₁.next.add h₂.next,h₁.energy.add h₂.energy,fun p hp => ?_,
    fun p hp => ?_⟩
  · rw [Pi.add_apply,radial_add _ (h₁.along.rapid hp) (h₂.along.rapid hp),
      h₁.free _ hp,h₂.free _ hp,zero_add]
  simp only [Pi.add_apply,radial_add _ (h₁.next.rapid hp) (h₂.next.rapid hp),
    hl.add _ hp (h₁.along.rapid hp) (h₂.along.rapid hp),add_smul,smul_add]
  rw [← h₁.equation p hp,← h₂.equation p hp]
  abel

lemma Solves.scale (hl : Operator I L) (h₁ : Solves v I L A T W d)
    (he : Scalar I e) : Solves v I L (fun p => e p • A p) (fun p => e p • T p)
      (fun p => e p • W p) (e*d) := by
  refine ⟨.scale he h₁.along,.scale he h₁.next,he.mul h₁.energy,fun p hp => ?_,fun p hp => ?_⟩
  · rw [radial_scale _ (h₁.along.rapid hp),h₁.free p hp,smul_zero]
  rw [radial_scale _ (h₁.next.rapid hp),hl.scale p hp (h₁.along.rapid hp),
    smul_comm (mom p) (e p) (A p),← h₁.equation p hp,Pi.mul_apply,smul_sub,smul_add,
    smul_comm (e p) (mom p),smul_smul (e p) (d p)]

lemma Solves.congr (h₁ : Solves v I L A T W d) (he : EqOn B A (Sector I)) :
    Solves v I L B T W d :=
  ⟨h₁.along,h₁.next,h₁.energy,h₁.free,fun p hp => by rw [he hp,h₁.equation p hp]⟩

end Corner.ShapeFlow
