module
public import Resonant.ShapeTrial.Cutoff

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
variable {D₀ : Slab (interior B.K)} {X₀ : Window D₀ → Wave}

lemma sum_product (Z : Entries) (R : Axis → ShapeAmp.Action) (n : ℕ)
    (q : Window D) (f : Wave) (i : Axis) :
    power (ShapePencil.product Z R i) n q f =
      ∑ j, coef (ShapePeel.sample (Z i j) n) q (R j q.p f) := by
  simp only [power,ShapePencil.product,Triangular.eval,Finset.sum_apply,Finset.smul_sum,trunc_eq]
  rw [Finset.sum_comm]

lemma sum_row (Z : Entries) (n : ℕ) (q : Window D) (f : Wave) (i : Axis) :
    flux Z (n+1) q f i =
      power (ShapePencil.product Z front i) (n+1) q f +
        (q.h:ℂ) • power (ShapePencil.product Z back i) n q f := by
  unfold flux power
  rw [Triangular.tail,Triangular.tail]
  simp only [ShapePencil.row,Pi.add_apply,Triangular.add,smul_add,add_assoc]

lemma distribute (Z : Entries) (n : ℕ) (q : Window D) (f : Wave) (i : Axis) :
    flux Z (n+1) q f i = ∑ j,
      (coef (ShapePeel.sample (Z i j) (n+1)) q (front j q.p f) +
      (q.h:ℂ) • coef (ShapePeel.sample (Z i j) n) q (back j q.p f)) := by
  rw [sum_row,sum_product,sum_product,Finset.smul_sum,Finset.sum_add_distrib]



def term (B : ShapeStrip.Block v P) (S : Scale) (Z : Entries) (n : ℕ)
    (q : Window D) (f : Wave) (i j : Axis) :=
  coef (gap B S i j (Z i j) (n+1)) q (front j q.p f) +
    (q.h:ℂ) • coef (gap B S i j (Z i j) n) q (back j q.p f)

theorem identity (hf : rapidWave f) (B : ShapeStrip.Block v P) (S : Scale) (Z : Entries)
    (n : ℕ) (q : Window D) (i : Axis) :
    Flux.rowWave S (B.Y q.ρ) q.h (q.mode f) i - (q.h:ℂ) • rows Z (n+1) q f i =
      q.mode (∑ j, term B S Z n q f i j) := by
  funext z x
  simp only [Pi.sub_apply,Flux.rowWave,q.part hf]
  simp only [rows,distribute,Window.mode,ShapeFrame.spin,Pi.smul_apply,smul_eq_mul,
    Finset.sum_apply,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [term,coef,gap,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Complex.ofReal_sub,
    Complex.ofReal_mul]
  ring

lemma term_order (hZ : ShapePeel.Expansion B Z) (hs : S.L.potential = v.lower)
    (hx : Bundle X₀) (n : ℕ) (i j : Axis) :
    Order (n+2) (fun q => term B S Z n q (X₀ q) i j) :=
  (entry hZ hs (hx.act (hZ.front_ok j).op) (n+1) i j).add
    (entry hZ hs (hx.act (hZ.back_ok j).op) n i j).shift

lemma row_order (hZ : ShapePeel.Expansion B Z) (hs : S.L.potential = v.lower)
    (hx : Bundle X₀) (n : ℕ) (i : Axis) :
    Order (n+2) (fun q => Flux.rowWave S (B.Y q.ρ) q.h (q.mode (X₀ q)) i -
      (q.h:ℂ) • rows Z (n+1) q (X₀ q) i) := by
  have he := Order.sum (Y := fun q j => term B S Z n q (X₀ q) i j)
    (term_order hZ hs hx n i)
  exact he.mode.congr fun q => identity (hx.rapid q) B S Z n q i

end Corner.ShapeTrial
