module
public import Resonant.PulseArc.Geometry

@[expose] public noncomputable section
namespace Corner.PulseArc
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce RankOne Directional Control
variable {N : ℕ} {d : Data N} {D K : Set (E N)} {v : Normal} {U V V₀ : Family N}
  {x y z : E N} {ψ f g φ : Field N} {χ η w : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ}
  {p : Pulses N} {i k n j : ℕ} {m : ℤ}
  {W Y B₀ : Coeff N} {F G Z₀ : E N → Line} 
  {A₀ W₀ : Past N} {Y₀ : Set (Field N)} {p₀ T₀ pwr : ℝ}
  {Ξ : ℕ → Controls → ScalarChart N} {u : Field N} {r₀ r₁ : Controls}
  {B : Base N} {u₀ v₀ w₀ a₀ b₀ z₀ : X B} {Φ : RealChart N}
  {T : Outside.Collar B.d} {M : Annulus.Frame B.d D ρ}
open Isolate Corner.Complement
variable {Z₁ V₁ : ℝ → X B} {μ : Line} {f₀ g₀ : X B}
variable {κ β θ q P Q : ℝ} {hh : Down p.H}
open Corner.Separation
open Pulse
variable {r₂ r₃ : Controls} {Ξ' : ℕ → Controls → ScalarChart N}
open Turning
variable {g₁ y₁ c₁ f₁ h₁ : ℕ → Controls → Line} {η ξ δ : ℝ}
variable {m₁ : ℕ} {b₁ : ℝ} {σ : ScalarChart N}

def Roots (p : Pulses N) (d : Data N) (Ξ : ℕ → Controls → ScalarChart N) (Q : ℝ) :=
  ∀ ε > (0:ℝ), ∀ᶠ i in atTop, ∀ r, Box r →
    ∀ t : ℝ, |t| ≤ p.H i^Q → RootEstimates (p.dataAt d r) (p.H i) t p.L ε (Ξ i r)

def PhysicalOn (p : Pulses N) (d : Data N) (D : Set (E N)) (A₀ : Past N)
    (Ξ : ℕ → Controls → ScalarChart N) (A : ℝ) (M : ℕ) (Q : ℝ) :=
  ∀ᶠ i in atTop, ∀ r, Box r → ∃ j,
    PhysicalWindow (p.dataAt d r) D (adjusted p d A₀ i r) A M (p.H i) p.L Q (Ξ i r) j

lemma on_box (hw : Minimum.Fits B p A₀ Ξ γ κ θ q β hh) (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ r, Box r → ∀ t ∈ timeBox (p.H i) q,
      let d := p.dataAt B.d r
      let U := adjusted p B.d A₀ i r
      let σ := PulseChart.finish B p A₀ Ξ κ i r
      ContinueMode d U (p.H i) t σ.toRealChart ∧
      Minimum d U (p.H i) t (p.H i^θ) σ.toRealChart ∧
      ContDiffAt ℝ ∞ σ.s t ∧ 0 < σ.s t ∧ |σ.s t - 1| ≤ ε := by
  have hg := PulseChart.spectrum hw
  filter_upwards [indexed_iff.mp hw.slices,hg.1,hg.2.1 _ he] with i hi hj hk r hr t ht
  let j : ControlLine := (⟨r,hr⟩,⟨r,hr⟩)
  have h₁ := (hi j).self_of_nhds _ ht
  have h₂ := ((hj j).self_of_nhds.2 _ ht).2.1
  have h₃ := hk j _ ht
  simp only [Function.uncurry_def,pulsePath,j,alongControl,FiniteMean.move_zero] at h₁ h₂ h₃
  exact ⟨h₁.frame,h₁.minimum,h₂.1,h₂.2.1,h₃⟩

lemma start (hw : Minimum.Fits B p A₀ Ξ γ κ θ q β hh)
    (hf : Freeze v p B.d D U A₀ γ p₀ Ξ) :
    ∀ᶠ i in atTop, ∀ r, Box r →
      let d := p.dataAt B.d r
      let R := adjusted p B.d A₀ i r
      let σ := Ξ i r
      Geometry d ∧ p.H i ^ γ ≤ σ.M₃ d 0 ∧ |σ.b 0| < p.H i ^ p.L / 2 ∧
        ∀ c, Level d (p.H i) (R (p.H i)) c → c ≠ σ.b 0 → p.H i ^ p.L ≤ |c| := by
  obtain ⟨_,_,hz⟩ := hf.2.2.1
  filter_upwards [hz,indexed_iff.mp hw.slices] with i hi hj r hr
  have ht : (0:ℝ) ∈ timeBox (p.H i) q :=
    abs_le.mp (by rw [abs_zero]; exact Real.rpow_nonneg (hh.1 i).le _)
  have hs := (hj (⟨r,hr⟩,⟨r,hr⟩)).self_of_nhds 0 ht
  simp only [Function.uncurry_def,pulsePath,alongControl,FiniteMean.move_zero] at hs
  have hc : |(Ξ i r).b 0| < p.H i ^ p.L/8 := hs.center
  have hu := hi.2 r hr
  exact ⟨(Directional.alter B hs.mean).ok,hu.2.1,by linarith only [hc,abs_nonneg ((Ξ i r).b 0)],
    hu.2.2.2.1⟩



theorem windows (hc : DataOn hh (PulseChart.finish B p A₀ Ξ κ) q a)
    (hw : ∀ᶠ Q in atTop, Minimum.Fits B p A₀ Ξ γ κ θ Q β hh)
    (hf : Freeze v p B.d D U A₀ γ p₀ Ξ)
    (hr : ∀ᶠ Q in atTop, Roots p B.d (PulseChart.finish B p A₀ Ξ κ) Q)
    (hp : ∀ᶠ Q in atTop, PhysicalOn p B.d D A₀ (PulseChart.finish B p A₀ Ξ κ) b₁ m₁ Q) :
    ∀ᶠ Q in atTop, Tail.Scalars p B.d D A₀ (PulseChart.finish B p A₀ Ξ κ) b₁ m₁ γ θ Q := by
  filter_upwards [hc.shapes,hw,hr,hp] with Q hs hw hr hp η hη
  have ha := hc.pos
  let ε := min η (min (a^2/4) (η*a^2/4))
  have hε : 0 < ε := by unfold ε; positivity
  have he : ε ≤ a^2/4 := (min_le_right ..).trans (min_le_left ..)
  have hd : ε ≤ η*a^2/4 := (min_le_right ..).trans (min_le_right ..)
  filter_upwards [hs _ hε he,hp,hr ε hε,start hw hf,on_box hw hη] with i hi hj hk hl ht r hu
  obtain ⟨ha',h₁,h₂⟩ := hi r hu
  obtain ⟨j,hj⟩ := hj r hu
  obtain ⟨hg,hm,hb,hz⟩ := hl r hu
  refine scalar hg (hh.1 i) hj hm hb hz h₁ h₂ (min_le_left ..) ?_ (hk _ hu) (ht _ hu)
  exact (show 4*ε ≤ η*a^2 by linarith only [hd]).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le ha' 2) hη.le)


end Corner.PulseArc
