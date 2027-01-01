module
public import Resonant.ShapeTrial.Bundle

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

def Decay (X : Window D → Wave) (j : ℕ) :=
  ∃ C > 0, ∀ q z x, (1+|z|)^j * ‖X q z x‖ ≤ C * Real.exp (-|z|)

lemma Decay.add (hx : Decay X j) (hy : Decay Y j) : Decay (fun q => X q + Y q) j := by
  obtain ⟨C,hC,h⟩ := hx
  obtain ⟨D,hD,h'⟩ := hy
  refine ⟨C+D,by positivity,fun q z x => ?_⟩
  simp only [Pi.add_apply,add_mul]
  exact (mul_le_mul_of_nonneg_left (norm_add_le ..) (by positivity)).trans
    ((mul_add ..).le.trans (add_le_add (h q z x) (h' q z x)))

lemma Decay.scale (hx : Decay X j) (hd : Limited d) : Decay (fun q => d q • X q) j := by
  obtain ⟨C,hC,h⟩ := hx
  obtain ⟨D,hD,h'⟩ := hd
  refine ⟨D*C,by positivity,fun q z x => ?_⟩
  simp only [Pi.smul_apply,smul_eq_mul,norm_mul,mul_left_comm ((1+|z|)^j)]
  rw [mul_assoc _ C]
  exact mul_le_mul (h' q) (h q z x) (by positivity) hD.le

lemma decay {Y : Plane → Wave} (ha : Amp I Y) (D : Slab I) (j : ℕ) :
    Decay (fun q : Window D => Y q.p) j := by
  induction ha with
  | wave hf =>
    obtain ⟨C,hC,h⟩ := hf.fast.weight D.inside D.compact j one_pos
    refine ⟨C,hC,fun q z x => ?_⟩
    simpa [field,Envelope.toWave,ShapePulse.fiber,Window.p] using h _ q.mem x z
  | add _ _ i l => exact i.add l
  | scale hd _ i => exact i.scale (limited hd D)
  | congr _ he i =>
    obtain ⟨C,hC,h⟩ := i
    exact ⟨C,hC,fun q z x => by dsimp only; rw [he q.hp]; exact h q z x⟩

lemma Bundle.decay (hx : Bundle X) (j : ℕ) : Decay X j := by
  induction hx with
  | term h => exact ShapeTrial.decay h D j
  | add _ _ i l => exact i.add l
  | scale hd _ i => exact i.scale hd

lemma Bundle.bound (hx : Bundle X) (j : ℕ) :
    ∃ C > 0, ∀ q z x, (1+|z|)^j * ‖X q z x‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := hx.decay j
  refine ⟨C,hC,fun q z x => (h q z x).trans ?_⟩
  exact mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr (by simp))

lemma Bundle.exterior (hx : Bundle X) (j n : ℕ) :
    ∃ C > 0, ∀ᶠ q in limit D, ∀ z x, Rlog q.h ≤ |z| →
      (1+|z|)^j * ‖X q z x‖ ≤ C * q.h^n := by
  obtain ⟨C,hC,h⟩ := hx.decay j
  refine ⟨C,hC,?_⟩
  filter_upwards [toward.eventually (Shear.log_exp n)] with q he z x hz
  exact (h q z x).trans (mul_le_mul_of_nonneg_left
    ((Real.exp_le_exp.mpr (neg_le_neg hz)).trans he) hC.le)

lemma Bundle.norm (hx : Bundle X) : ∃ C > 0, ∀ q, ‖rep (X q)‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := hx.bound 2
  exact ⟨C * Flux.baseSize,mul_pos hC Flux.base_pos,fun q =>
    Flux.Major.bound (h q) (Meridian.read (Meridian.mem (hx.rapid q)))⟩

end Corner.ShapeTrial
