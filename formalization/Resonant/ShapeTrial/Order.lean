module
public import Resonant.ShapeTrial.Bulk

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

def Order (n : ℕ) (X : Window D → Wave) :=
  ∃ C > 0, ∀ᶠ q in limit D, Flux.Major (X q) (C*q.h^n)

namespace Order

lemma congr (hx : Order n X) (he : ∀ q : Window D, Y q = X q) :
    Order n Y := by
  obtain ⟨C,hC,h⟩ := hx
  exact ⟨C,hC,h.mono fun q hq => by rw [he q]; exact hq⟩

lemma add (hx : Order n X) (hy : Order n Y) : Order n (fun q => X q + Y q) := by
  obtain ⟨A,hA,h⟩ := hx
  obtain ⟨B,hB,g⟩ := hy
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [h,g] with q hh hg z x
  refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (by positivity)).trans ?_
  rw [mul_add,add_mul]
  exact add_le_add (hh z x) (hg z x)

lemma mode (hx : Order n X) : Order n (fun q => q.mode (X q)) := by
  obtain ⟨A,hA,h⟩ := hx
  refine ⟨A,hA,?_⟩
  filter_upwards [h] with q hh z x
  simpa only [q.mode_norm] using hh z x

lemma shift (hx : Order n X) : Order (n+1) (fun q => (q.h:ℂ) • X q) := by
  obtain ⟨A,hA,h⟩ := hx
  refine ⟨A,hA,?_⟩
  filter_upwards [h] with q hh z x
  simp only [Pi.smul_apply,smul_eq_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg q.pos.le]
  rw [mul_left_comm,pow_succ' q.h,mul_left_comm A]
  exact mul_le_mul_of_nonneg_left (hh z x) q.pos.le

lemma relax (hx : Order (n+1) X) : Order n X := by
  obtain ⟨A,hA,h⟩ := hx
  exact ⟨A,hA,h.mono fun q hh => Flux.major_of_le (hh) (by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (pow_nonneg q.pos.le n) q.small) hA.le)⟩

lemma sum {Y : Window D → Axis → Wave} (h : ∀ j, Order n (fun q => Y q j)) :
    Order n (fun q => ∑ j, Y q j) := by
  simp_rw [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

end Order

def coef (T : ShapeOrder.Family) (q : Window D) (f : Wave) : Wave :=
  fun z x => (T (q.ρ,q.h) (z,x):ℂ) * f z x

lemma trunc_eq (T : ℕ → Profile) (n : ℕ) (q : Window D) (f : Wave) :
    coef (ShapePeel.sample T n) q f =
      Triangular.eval n (q.h:ℂ) (fun i => f * field (T i) q.p) := by
  funext z x
  simp only [coef,ShapePeel.sample,field,Envelope.toWave,ShapePulse.fiber,Window.p,
    Triangular.eval,Finset.sum_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,
    Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma trunc_ok (hZ : Table I Z) (hx : Bundle X) (i j : Axis) (n : ℕ) :
    Bundle (fun q => coef (ShapePeel.sample (Z i j) n) q (X q)) := by
  simp only [trunc_eq]
  refine Bundle.time_eval n (a := fun l q => X q * field (Z i j l) q.p) fun l => ?_
  obtain ⟨_,hh⟩ := hZ.reg i j l
  exact hx.act (Acts.symbol hZ.openSet hh).op

end Corner.ShapeTrial
