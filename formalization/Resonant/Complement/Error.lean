module
public import Resonant.Complement.Inverse

@[expose] public noncomputable section
namespace Corner.Complement
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce RankOne Directional Control
variable {N : ℕ} {d : Data N} {D K : Set (E N)} {v : Normal} {U V V₀ : Family N}
  {x y z : E N} {ψ f g φ : Field N} {χ η w : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ}
  {p : Pulses N} {T : Outside.Collar d} {i k n j : ℕ} {m : ℤ}
  {W Y B₀ : Coeff N} {F G Z₀ : E N → Line} {M : Annulus.Frame d D ρ}
  {A₀ W₀ : Past N} {Y₀ : Set (Field N)} {p₀ T₀ pwr : ℝ}
  {Ξ : ℕ → Controls → ScalarChart N} {u : Field N} {r₀ r₁ : Controls}
  {B : Base N} {u₀ v₀ w₀ a₀ b₀ z₀ : X B} {Φ : RealChart N}

lemma sup (he : Realizes B f u₀) (hc : 0 ≤ C) (hs : SupLE B.d f C) : ‖u₀‖ ≤ C := by
  apply (ContinuousMap.norm_le _ hc).mpr
  intro y
  rw [← he y,Real.norm_eq_abs]
  exact hs y y.2

lemma operate_cont (hd : Geometry d) (hu : ClassicalField d (V h)) (hf : ClassicalField d f) :
    ContinuousOn (Slow.operate (Z d V h) h f) d.closed := by
  have hz : ContinuousOn (Z d V h) d.closed :=
    (continuousOn_const.mul ((Counting.cont hu).sub
      (fun _ hx => (hd.mean_smooth _ hx).continuousAt.continuousWithinAt))).div_const h
  exact (continuousOn_const.mul (Physical.lap_cont hf.1)).add (hz.mul (Counting.cont hf))

def defect (B : Base N) (V : Family N) (p : Pulses N) (W₀ : Past N)
    (Ψ G : ℕ → Field N) (i : ℕ) (r : Controls) :=
  restrict B (Slow.operate (Z B.d V (p.H i)) (p.H i) (Ψ i) - G i) +
    (2 / p.H i) • (restrict B (W₀ i r (p.H i)) * restrict B (Ψ i))

lemma defect_rep (q : FiniteMean.History v B.d D V p A₀ W₀) (hh : Down p.H)
    (hr : ContinuousOn (W₀ i r₀ (p.H i)) B.d.closed) (hu : ClassicalField B.d (V (p.H i)))
    {G : ℕ → Field N} (hf : ClassicalField B.d (Ψ i)) (hg : ContinuousOn (G i) B.d.closed) :
    Realizes B (Slow.operate (Slow.frozen B.d p A₀ i r₀) (p.H i) (Ψ i) - G i)
      (defect B V p W₀ Ψ G i r₀) := by
  have he := restrict_real (B := B) ((operate_cont B.ok hu hf).sub hg)
  intro x
  rw [defect,ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.mul_apply,
    ← he x,← restrict_real (B := B) hr x,← restrict_real (B := B) (Counting.cont hf) x]
  simp only [Pi.sub_apply,Slow.operate,Slow.potential_eq q hh,smul_eq_mul]
  ring

lemma defect_deriv {G : ℕ → Field N}
    (hf : FieldVariation B.d B.d.closed (fun t => W₀ i (move r₀ r₁ t) (p.H i)) f) :
    HasDerivAt (fun t => defect B V p W₀ Ψ G i (move r₀ r₁ t))
      ((2/p.H i) • (restrict B f * restrict B (Ψ i))) 0 := by
  have he : HasDerivAt (fun t => restrict B (W₀ i (move r₀ r₁ t) (p.H i))) (restrict B f) 0 :=
    PulsePrep.variation B hf
  exact ((he.mul_const (restrict B (Ψ i))).const_smul (2/p.H i)).const_add _

lemma defect_deriv_bound {T : Outside.Collar B.d} (q : Slow.Patch B.d D T K) (hy : Slow.SeriesBound T K Y)
    (n : ℕ) :
    ∃ C > 0, ∀ h ∈ Ioc (0:ℝ) 1, ∀ f, Smooth B.d.closed f → SupLE B.d f (h^2) →
      EqOn f 0 (B.d.closed ∩ Locality.coreTube B.d D h) →
      ‖(2/h) • (restrict B f * restrict B (RefBuild.innerSum T.ρ Y n h))‖ ≤ C*h^(n+1) := by
  obtain ⟨C,hC,hb⟩ := hy.tail q n n
  refine ⟨2*C,by positivity,fun h hh f hf hs he => ?_⟩
  have hp := hh.1
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  rw [ContinuousMap.smul_apply,ContinuousMap.mul_apply,smul_eq_mul,Real.norm_eq_abs,
    ← restrict_real (B := B) (PulsePrep.cont hf) x,
    ← restrict_real (B := B) (Counting.cont (hy.classical q n h)) x]
  by_cases hx : (x:E N) ∈ Locality.coreTube B.d D h
  · rw [he (show (x:E N) ∈ B.d.closed ∩ Locality.coreTube B.d D h from ⟨x.2,hx⟩),
      Pi.zero_apply,zero_mul,mul_zero,abs_zero]
    positivity
  rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 2/h)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (hs _ x.2)
    (hb _ hh x hx) (abs_nonneg _) (sq_nonneg _)) (by positivity : 0 ≤ 2/h)).trans_eq ?_
  rw [pow_succ _ n]
  field_simp


end Corner.Complement
