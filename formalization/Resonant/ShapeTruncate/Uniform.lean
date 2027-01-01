module
public import Resonant.ShapeTruncate.Tail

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

lemma tail_rapid (ha : ∀ i, ShapeAmp.Amp I (U i)) (ho : IsOpen I)
    (hp : p.1 ∈ ShapeODE.Sector I) (J m : ℕ) :
    ∀ᶠ y : Hub in 𝓝 0, rapidWave (tail U J m p y.1) := by
  have hs : ∀ i, ShapeAmp.Amp I (rest U J i) := fun i => ha (J+i)
  filter_upwards [ShapeTransport.restrict
    (P := fun p : Params => fun y => rapidWave (poly (rest U J) m p.1 p.2 y))
    (rapid hs ho hp m)] with y hy
  exact smul_rapid hy _

theorem uniform (H : Ready B K S γ C ε) (ha : ∀ i, ShapeAmp.Amp (interior B.K) (U i))
    (i j k l J m : ℕ) :
    ∃ b > 0, ∀ p ∈ region K v γ, Estimate (tail U J m p) i j k l b := by
  have hc := ShapeRemainder.region_compact (v := v) (γ := γ) H.compact
  exact ShapeRead.compact (D := tail U J m) hc
    (fun _ hp => tail_at ha isOpen_interior ⟨H.inside hp.1.1,trivial⟩ _ _)
    (fun _ hp => tail_rapid ha isOpen_interior ⟨H.inside hp.1.1,trivial⟩ _ _) i j k l

lemma long (Z₀ : Core v I γ d R N M) (hk : IsCompact I) (hi : I ⊆ interior K)
    (H : Ready B K S γ C ε) (hZ : ShapePeel.Expansion B Z)
    (ha : ShapeFlow.Series v (interior B.K) (ShapePencil.powers Z) U E)
    (i j k l m : ℕ) :
    ∀ᶠ o in (atTop : Filter ℕ), ∀ᶠ a in R.l,
      Estimate (ShapeRemainder.error B U d R N M (o,a)) i j k l ((R.h a)^m) := by
  refine (eventually_orders (R := R) (P := fun r => Estimate
    (ShapeRemainder.error B U d R N M r) i j k l ((R.h r.2)^m))).mp ?_
  apply ShapeRead.small (ShapeRemainder.small Z₀ hk hi H hZ ha) _ i j k l m
  have ht := ShapeRemainder.local_rapid Z₀ hk hi H ha.amp
    (JetPull.Near.self (orders R) (fun _ => (0:Hub)))
  filter_upwards [ht] with r hr
  filter_upwards [hr] with y hy
  exact sub_rapid (ShapeRemainder.actual_rapid ..) hy

end Corner.ShapeTruncate
