module
public import Resonant.ShapeTransport.Bounds
public import Resonant.Triangular.Eval

@[expose] public noncomputable section
namespace Corner.ShapeTruncate
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeStrip Away Mixed JetPull ShapeZone
open ShapeBox (Hub)
open ShapeCount (Ready)
open WaveBounds (orders eventually_orders)
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {S : Scale}
  {a b h t x z r s c C ρ ε δ κ η α γ D : ℝ} {l m n j i : ℕ}
  {B : Block v P} {ι : Type} {R : Regime ι} {d : ι → ℝ} {N M : ι → ℕ}
  {Z : ShapePencil.Entries} {U : ShapeAmp.Terms} {E : ShapeAmp.Energy}
  {w : ι → Hub} {w₀ : ℕ × ι → Hub} {b₀ : Bool}
open ShapeOrbit (observe)
open ShapeRead (Estimate)
open ShapeRemainder (Params base region)
open ShapeOrbit (tilt poly delay)
open ShapeTransport (coeff)
variable {k o J : ℕ} {p : Params} {y : Plane}

def rest (U : ShapeAmp.Terms) (J : ℕ) := fun i => U (J+i)

def tail (U : ShapeAmp.Terms) (J m : ℕ) (p : Params) : Plane → Wave :=
  (fun y : Plane => ShapeTransport.weight J y.2) • poly (rest U J) m p.1 p.2

lemma poly_split (U : ShapeAmp.Terms) (J m : ℕ) (p : Params) :
    poly U (J+m) p.1 p.2 = poly U J p.1 p.2 + (p.2:ℂ)^J • tail U J m p := by
  funext y
  change poly U (J+m) p.1 p.2 y = poly U J p.1 p.2 y +
    (p.2:ℂ)^J • (ShapeTransport.weight J y.2 • poly (rest U J) m p.1 p.2 y)
  simp only [poly,Triangular.split,rest,ShapeTransport.weight,smul_smul,delay,Complex.ofReal_mul,mul_pow]

lemma near (ho : IsOpen I) (hp : p.1 ∈ ShapeODE.Sector I) :
    ∀ᶠ q : Params × Hub in 𝓝 (p,0), tilt q.1.1 q.2.1 ∈ ShapeODE.Sector I := by
  have ht : tilt p.1 (0:Hub).1 ∈ ShapeODE.Sector I := by simpa [tilt] using hp
  have hc : ContDiff ℝ ∞ (fun q : Params × Hub => tilt q.1.1 q.2.1) := ShapeOrbit.tilt_smooth.comp
    ((contDiff_fst.comp contDiff_fst).prodMk (contDiff_fst.comp contDiff_snd))
  exact (hc.continuous.tendsto (p,0)).eventually ((ShapeODE.opened ho).mem_nhds ht)

lemma rapid (ha : ∀ i, ShapeAmp.Amp I (U i)) (ho : IsOpen I)
    (hp : p.1 ∈ ShapeODE.Sector I) (m : ℕ) :
    ∀ᶠ q : Params × Hub in 𝓝 (p,0), rapidWave (poly U m q.1.1 q.1.2 q.2.1) := by
  filter_upwards [near ho hp] with q hq
  exact Truncated.rapid_eval (fun i => (ha i).rapid hq) _ _

lemma tail_at (ha : ∀ i, ShapeAmp.Amp I (U i)) (ho : IsOpen I)
    (hp : p.1 ∈ ShapeODE.Sector I) (J m : ℕ) :
    ContDiffAt ℝ ∞ (fun q : Params × Hub => observe (tail U J m q.1) q.2) (p,0) := by
  have hs : ∀ i, ShapeAmp.Amp I (rest U J i) := fun i => ha (J+i)
  exact ShapeTransport.scaled (d := fun _ y => ShapeTransport.weight J y.2)
    (F := fun p : Params => poly (rest U J) m p.1 p.2)
    ((ShapeTransport.weight_smooth J).comp (contDiff_snd.comp contDiff_snd)).contDiffAt
    (ShapeOrbit.moving_at hs ho m (p,0) (near ho hp).self_of_nhds)
    (rapid hs ho hp m)

end Corner.ShapeTruncate
