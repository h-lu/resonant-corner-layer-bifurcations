module
public import Resonant.PulseMixed.Tests

@[expose] public noncomputable section
namespace Corner.PulseMixed
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Locality
variable {ι : Type} {R : Regime ι} {i j k n : ℕ}
  {N : ℕ} {B : Base N} {d : Data N} {D : Set (E N)} {U V F G : Family N}
  {φ ψ f g : Field N} {z w q u : X B} {v : Normal}
  {a b c r t s' h κ γ L K ε η : ℝ} {x y : E N}
  {I : ι → ℕ} {α β : ι → ℝ} {Φ Ψ : ι → Field N} {Y W : ι → Family N}
  {H ν : ℕ → ℝ} {J : ℕ → ℕ} {Ψ₀ : ℕ → Field N}
open RingGap Annulus FiniteMean
variable {A₀ W₀ : Past N} {p : Pulses N} {r₀ r₁ : Controls}
  {P : Controls → Field N} {C : Controls → Family N} {Y₀ : Set (Field N)} {m : ℕ} {d₀ J₂ ρ : ℝ}
open Directional Corner.Complement
variable {Ξ : ℕ → Controls → ScalarChart N} {χ : RealChart N} {T pwr : ℝ}
  {μ : Line} {Z₁ X₁ : ℝ → X B} {G₁ : ℝ → Field N}
open PulseLine
variable {τ : ι → ℝ} {e z₀ : ι → X B} {f₀ : ι → RealPath N}
  {δ : ι → ℝ} {u₁ : ι → Controls}
open Mixed
variable {R₀ : Regime ι} {P₁ P₂ : ι → ℝ → X B} {Λ : ι → Line}
variable {hh : Down p.H}
open PulseCoeff Up
variable {O : Opens (ℝ × ℝ)} {E₀ : ℝ × ℝ → Field N} {Z₀ : ℝ × ℝ → X B}
  {l : ℕ} {j₀ : ControlLine} {σ : ι → ℝ} {π₀ : ι → ControlLine}
variable (q₀ : PulseCoeff.Selected B v D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀ J)
variable {R₁ : Refs N} {W₁ : Jets N} {χ₁ χ₂ : Line} {b₀ : ℝ} {S : Set (Data N)}
  {r₂ : Controls} {M : Coeff N} {h₀ : ℝ}

open Control
variable (c₀ : PulseMatch.Setting v B.d p R₁ W₁)

open PulseMatch
variable {G₀ G₁ : ℕ → ℝ → Controls → Field N} {m₀ : ℕ}


theorem spatial (hh : Down H) (hp : ∀ k, Envelope B.d H k G₀)
    (hv : RapidOn B.d H G₀) (k : ℕ) (K : ℝ) :
    ∀ᶠ i in atTop, ∀ h ∈ grid H i, SquareJet B.d (G₀ i h) k (H i ^ K) := by
  let R := across (centers hh) (samples B.d H G₀)
  obtain ⟨C,hC,hb⟩ := (hp 0).standard hh
  have hs : ∀ᶠ z in R.l, Smooth B.d.closed z.2 := by
    apply over_iff.mpr
    filter_upwards [hb] with i hi f hf
    obtain ⟨h,ht,hw⟩ := hf
    exact (hw.jets B.ok (hi h ht)).1
  have he : ∀ᶠ z in R.l, Realizes B z.2 (Away.trace B z.2) :=
    hs.mono fun _ h => Away.trace_eq B h
  have h₀ : FlatOnSet R (fun _ => B.d.closed) Prod.snd := by
    intro a
    apply over_iff.mpr
    filter_upwards [hv a] with i hi f hf x hx
    obtain ⟨h,ht,hw⟩ := hf
    exact hw.bound hx (hi h ht x hx)
  have hm := Locality.interpolate hs he h₀ (fun j => sample_bounds B.ok hh (hp j)) k
  have hr := over_iff.mp ((hm.spatial hs he).flat K)
  filter_upwards [hr,hb] with i hi ha h ht
  exact to_square (ha _ ht) (fun f hf => hi f ⟨h,ht,hf⟩)

include q₀ c₀

theorem matched (hv : Calibrated v) (hu : Reference v B.d D U) (hγ : 0 < γ)
    (hr : ρ < B.d.r₀) (k l : ℕ) (K : ℝ) :
    ∀ᶠ i in atTop, ∀ h ∈ Icc (p.H i/2) (2*p.H i),
      SquareJet B.d (fun r x => logD l
        (fun t => Corner.adjusted p B.d A₀ i r t x - R₁ (p.dataAt B.d r) D t x) h) k
          ((p.H i)^K) :=
  spatial (B := B) q₀.built.1 (polynomial q₀ c₀ hv hr l) (temporal q₀ c₀ hv hu hγ hr l) k K


end Corner.PulseMixed
