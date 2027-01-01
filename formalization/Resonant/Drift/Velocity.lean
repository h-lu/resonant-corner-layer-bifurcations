module
public import Resonant.Drift.Mixed

@[expose] public noncomputable section
namespace Corner.Drift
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

def velocity (B : Base N) (Ξ : ℕ → Controls → ScalarChart N) (i : ℕ) (r : Controls) :=
  deriv (vecD B (Ξ i r).toRealChart) 0

lemma velocity_poly (ch : Charts B p A₀ Ξ γ T₀ pwr) (hh : Down p.H) :
    Poly p.H (velocity B Ξ) := by
  simpa only [iteratedDeriv_one] using! Control.center hh
    (F := fun i r => vecD B (Ξ i r).toRealChart) ((ch.paths hh).vector 1)

lemma slope_poly (ch : Charts B p A₀ Ξ γ T₀ pwr) (hh : Down p.H) :
    Poly p.H (fun i r => deriv (Ξ i r).b 0) := by
  simpa only [iteratedDeriv_one] using Control.center hh
    (F := fun i r => (Ξ i r).b) ((ch.paths hh).eigen 1)

lemma trial_rate (s₀ : Slow.Patch B.d D T K) (hy : Slow.SeriesBound T K Y)
    (hh : Down p.H) (n : ℕ) :
    Rate p.H (fun i _ => trial B T Y n p i) 0 := by
  obtain ⟨C,hC,h⟩ := hy.uniform s₀ n
  refine Rate.const hC ?_
  filter_upwards [(FiniteMean.center_limit hh).eventually RefBuild.small] with i hi
  rw [Real.rpow_zero,mul_one]
  refine sup (realized s₀ hy n p i) hC.le fun x _ => ?_
  simpa using! h _ ⟨hi.1,hi.2.le⟩ x trivial

lemma eigen_rate (hh : Down p.H) (hf : Freeze v p d D U A₀ γ p₀ Ξ) (a : ℝ) :
    Rate p.H (fun i r => (Ξ i r).b 0) a := by
  obtain ⟨C,hC,h⟩ := hf.2.2.1
  refine ⟨C,hC,?_⟩
  filter_upwards [h,PulsePrep.flat_mass hh a] with i hi he
  exact (Bound.real.mpr hi.1).mono (mul_le_mul_of_nonneg_left he hC.le)

lemma source (q : PulsePrep.Stage v B.d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (s₀ : Slow.Patch B.d D T K) (hy : Slow.SeriesBound T K Y) (hb : Slow.SeriesBound T K B₀)
    (hs : near B (p.dataAt B.d r₀) (adjusted p B.d A₀ i r₀) Φ (p.H i) p.L T₀)
    (he : ClassicalField B.d (V (p.H i))) (hw : Smooth B.d.closed (W₀ i r₀ (p.H i))) (n : ℕ) :
    Forced ((p.H i^2)⁻¹ • potential B (p.dataAt B.d r₀) (adjusted p B.d A₀ i r₀) (p.H i) 0)
      (trial B T Y n p i) ((p.H i^2)⁻¹ • (trial B T B₀ n p i + loss B T Y B₀ n p V W₀ i r₀)) := by
  have hh := q.built.1
  have he' := defect_rep (B := B) (Ψ := field (B := B) T Y n p) (G := field (B := B) T B₀ n p)
    q.past hh (PulsePrep.cont hw) he (hy.classical s₀ _ _) (Counting.cont (hb.classical s₀ _ _))
  refine fixed_source (hh.1 i) (hy.classical s₀ n _) (realized s₀ hy n p i) hs.center ?_
  intro x
  rw [ContinuousMap.add_apply,← realized s₀ hb n p i x]
  have ht : Slow.operate (Slow.frozen B.d p A₀ i r₀) (p.H i)
      (field (B := B) T Y n p i) x - field (B := B) T B₀ n p i x = loss B T Y B₀ n p V W₀ i r₀ x :=
    he' x
  rw [← ht,add_sub_cancel]
  rfl



lemma transfer (q : PulsePrep.Stage v B.d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (ch : Charts B p A₀ Ξ γ T₀ pwr) (s₀ : Slow.Patch B.d D T K)
    (hy : Slow.SeriesBound T K Y) (hb : Slow.SeriesBound T K B₀) (W : Coeff N) (n : ℕ) :
    ∀ᶠ i in atTop, ∀ r u, Box r → Box u → ∀ᶠ t in 𝓝 (0:ℝ),
      let w := move r u t
      pair B (velocity B Ξ i w) (trial B T B₀ n p i) =
        deriv (Ξ i w).b 0 * overlap B T Y n p Ξ i w +
        (Ξ i w).b 0 * pair B (velocity B Ξ i w) (trial B T Y n p i) -
        pair B (velocity B Ξ i w) (loss B T Y B₀ n p V W₀ i w) -
        2 * (overlap B T B₀ n p Ξ i w +
          pair B (vectorAt B Ξ i w) (loss B T Y B₀ n p V W₀ i w)) -
        (overlap B T (combined W Y) n p Ξ i w +
          pair B (vectorAt B Ξ i w) (remainder B T W Y n p A₀ i w)) := by
  have hh := q.built.1
  filter_upwards [open_slices ch hh,(FiniteMean.center_limit hh).eventually
    (Zoom.smoothN q.baseline.ref.1)] with i hs he r u hr hu
  obtain ⟨_,hw,_⟩ := (Slow.correction q.past hh B.ok s₀.label hr hu i).2.2
  filter_upwards [hs r u hr hu,hw.2.2.1] with t ht hw
  have hg := source q s₀ hy hb ht he.1 hw n
  have h := ht.frame.derivative (hh.1 i) hg ht.vector ht.pot ht.eigen
  simp only [map_add] at h
  simp only [overlap,remainder,velocity,vectorAt,factor,map_sub]
  linarith only [h]


end Corner.Drift
