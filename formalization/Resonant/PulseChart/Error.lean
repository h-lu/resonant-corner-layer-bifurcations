module
public import Resonant.PulseChart.Frame
public import Resonant.Locality.Laplacian

@[expose] public noncomputable section
namespace Corner.PulseChart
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

def lap (B : Base N) (p : Pulses N) (r : Controls) :=
  Directional.restrict B (Lap (p.dataAt B.d r).p)

lemma lap_real (hp : Smooth B.d.closed (p.dataAt B.d r₀).p) :
    Realizes B (Lap (p.dataAt B.d r₀).p) (lap B p r₀) :=
  restrict_real (Physical.lap_cont (d := B.d) fun x hx => (hp _ hx).of_le (by simp))

lemma lap_continuous (hf : PulseFamily B.d D U γ ρ Y₀ p) :
    ContinuousOn (lap B p) cubeSet := by
  intro r hr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/(N+1 : ℝ)
  have hd : 0 < δ := by unfold δ; positivity
  have he : N*δ < ε := by
    have hm : (N+1 : ℝ)*δ = ε := mul_div_cancel₀ _ (by positivity : (N+1:ℝ) ≠ 0)
    linarith
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hf.2.2.2.2 r hr 2 δ hd),
    self_mem_nhdsWithin] with s hs h
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (by positivity : 0 ≤ (N:ℝ)*δ)).mpr ?_) he
  intro x
  have h₁ := (hf.2.2.1 _ h).1
  have h₂ := (hf.2.2.1 _ hr).1
  change ‖lap B p s x - lap B p r x‖ ≤ _
  rw [← lap_real h₁ x,← lap_real h₂ x,Real.norm_eq_abs]
  have heq : Lap ((p.dataAt B.d s).p - (p.dataAt B.d r).p) x =
      Lap (p.dataAt B.d s).p x - Lap (p.dataAt B.d r).p x :=
    ((h₁ _ x.2).of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)).laplacian_sub
      ((h₂ _ x.2).of_le (by simp))
  rw [← heq]
  exact (Locality.lap_norm _ _).trans
    (mul_le_mul_of_nonneg_left (hs h 2 le_rfl _ x.2).le (by positivity))

def err (B : Base N) (p : Pulses N) (A₀ : Past N) (i : ℕ) (r : Controls) :=
  errD B (p.dataAt B.d r) (adjusted p B.d A₀ i r) (p.H i)

lemma residual_lap (hr : AtTime B p A₀ Ξ i r₀ T₀ t) (x : B.d.closed) :
    let d := p.dataAt B.d r₀
    let U := adjusted p B.d A₀ i r₀
    let h := timeH (p.H i) t
    (err B p A₀ i r₀ t - (-h) • lap B p r₀) x =
      (-(h^3) * Lap (U h - d.p) x + ((U h - d.p) x)^2 - (B.d.q x)^2) / h^2 := by
  dsimp only
  have hd : ContDiffAt ℝ 2 (p.dataAt B.d r₀).p x := (hr.hp _ x.2).of_le (by simp)
  have hu : ContDiffAt ℝ 2 (adjusted p B.d A₀ i r₀ (timeH (p.H i) t)) x :=
    (joint_slice (hr.reg _ x.2)).of_le (by simp)
  have ht := hr.time.ne'
  rw [ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul,err,← hr.err_real x,
    ← lap_real hr.hp x,Pi.sub_apply,residual,Corner.F]
  have he := hu.laplacian_sub hd
  change Lap (_ - _) x.val = Lap _ x.val - Lap _ x.val at he
  rw [he,show (p.dataAt B.d r₀).q = B.d.q from rfl]
  field_simp
  ring


end Corner.PulseChart
