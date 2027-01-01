module
public import Resonant.ShapeTrial.Spin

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

lemma difference (n : ℕ) (α : ℂ) (F G : ℕ → Wave) :
    Triangular.eval n α (fun i => F i - G i) =
      Triangular.eval n α F - Triangular.eval n α G := by
  simp only [Triangular.eval,smul_sub,Finset.sum_sub_distrib]

lemma applied_powers (Z : Entries) (n : ℕ) (q : Window D) (f : Wave) :
    power (powers Z) (n+1) q f =
      power free (n+1) q f + power (main Z) (n+1) q f -
      (q.h:ℂ) • power (rear Z) n q f := by
  unfold power
  rw [Triangular.tail,Triangular.tail,Triangular.tail]
  simp only [powers,Pi.add_apply,Pi.sub_apply,difference,Triangular.add,smul_add,smul_sub]
  abel


def flux (Z : Entries) (n : ℕ) (q : Window D) (f : Wave) (i : Axis) : Wave :=
  power (row Z i) n q f

def rows (Z : Entries) (n : ℕ) (q : Window D) (f : Wave) (i : Axis) : Wave :=
  q.mode (flux Z n q f i)

lemma flux_ok (hZ : Table I Z) (hx : Bundle X) (i : Axis) (n : ℕ) :
    Bundle (fun q => flux Z n q (X q) i) :=
  Bundle.time_eval n (a := fun j q => row Z i j q.p (X q)) fun j =>
    hx.act (hZ.row_ok i j).op

lemma row_rapid (hZ : Table I Z) (hx : Bundle X) (q : Window D) (i : Axis) (n : ℕ) :
    rapidWave (row Z i n q.p (X q)) :=
  (hx.act (hZ.row_ok i n).op).rapid q

lemma applied_main (hZ : Table I Z) (hx : Bundle X) (q : Window D) (n : ℕ) :
    power (main Z) n q (X q) = divisor q.p (flux Z n q (X q)) := by
  have hd : Truncated.Linear dz := op_linear (Acts.normal hZ.openSet).op q.hp
  unfold main divisor flux power
  rw [difference,difference,Triangular.smul,hd.eval (row_rapid hZ hx q 1)]

lemma applied_rear (hZ : Table I Z) (hx : Bundle X) (q : Window D) (n : ℕ) :
    power (rear Z) n q (X q) = dx (flux Z n q (X q) 2) :=
  ((op_linear (Acts.angle hZ.openSet).op q.hp).eval (row_rapid hZ hx q 2) n _).symm

lemma delay (Z : Entries) (n : ℕ) (q : Window D) (f : Wave) :
    (q.h:ℂ) • power (rear Z) (n+1) q f =
      (q.h:ℂ) • power (rear Z) n q f + (q.h:ℂ)^(n+1) • rear Z n q.p f := by
  unfold power
  rw [Triangular.succ,smul_add,smul_smul,pow_succ']

lemma total (hZ : Table I Z) (hx : Bundle X) (hρ : M.ρ = q.ρ) (v : Normal) (n : ℕ) :
    Flux.total v M q.h 1 (q.center v) (q.mode (X q)) (rows Z (n+2) q (X q)) =
      q.mode (radial v (X q) + (q.h:ℂ) • power (powers Z) (n+2) q (X q) -
        (q.h:ℂ)^(n+2) • ((q.h:ℂ) • rear Z (n+1) q.p (X q))) := by
  have hF (i) : rapidWave (flux Z (n+2) q (X q) i) := (flux_ok hZ hx i (n+2)).rapid q
  rw [Flux.total,q.central hρ (hx.rapid q) v n,Complex.ofReal_one,one_mul,
    show rows Z (n+2) q (X q) = fun i => q.mode (flux Z (n+2) q (X q) i) by rfl,
    q.divergence hF,← applied_main hZ hx,← applied_rear hZ hx,
    delay,applied_powers,← q.scale,← q.add]
  congr 1
  simp only [smul_add,smul_sub]
  rw [smul_comm (q.h:ℂ) ((q.h:ℂ)^(n+2))]
  abel

end Corner.ShapeTrial
