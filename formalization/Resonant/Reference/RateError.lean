module
public import Resonant.Reference.Layout
public import Resonant.Reference.LogCalc

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open NormalODE
variable {O S K : Set (E N)} {U V Y Z : E N → Line} {m n : ℤ}
    {p q ρ : Field N} {s σ t : ℝ} {v : Normal} {i j k : ℕ}

variable {A B : Line} {a b c : ℝ} {γ δ : Field N} {W : Coeff N} {l : ℕ}
variable {L : ℝ} {f g : Family N}
open Outside Physical
variable {η χ : Line} {T : Collar d} {z n' : E N}
namespace Layout
variable (P : Layout d)

def factor (z n : E N) (s : ℝ) :=
  -P.χb s * (fderiv ℝ d.m z n / rate d z)

def leadingHead := headTerm (amplitude d P.η P.χb) (phase d P.η)

lemma lead_eq (hd : Geometry d) (hz : z ∈ frontier d.Ω) (hn : Outward d.Ω z n')
    (hs : s ∈ Ico 0 P.b) :
    (fun h => P.leadingHead h (z-s • n')) =
      eMode (rate d (z-s • n')*s) (P.factor z n' s) (pulse 1 0) := by
  ext h
  rw [leadingHead,P.wall.lead_term hd P.eta P.short P.cut hz hn hs]
  simp [eMode,pulse,factor,mul_assoc]

lemma boundary_eq (z n : E N) (s : ℝ) :
    (fun h => boundaryTerm d P.χb h z n s) =
      eMode (rate d z*s) (P.factor z n s) (pulse 1 0) := by
  ext
  simp [boundaryTerm,eMode,eps,expo,pulse,factor,rate,neg_div,mul_assoc]

lemma factor_bound (hd : Geometry d) :
    ∃ A > 0, ∀ z ∈ frontier d.Ω, ∀ n, Outward d.Ω z n → ∀ s ∈ Ico 0 P.b,
      |P.factor z n s| ≤ A := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := 0) (b := P.b)).exists_bound_of_continuousOn
    P.cut.2.1.continuous.continuousOn
  have hf := flux_reg (rate_pos hd) (P.phase_ok hd).scale (smooth_m hd)
  obtain ⟨D,hD⟩ := (wall_compact hd).exists_bound_of_continuousOn
    (show ContinuousOn (flux (rate d) (phase d P.η) d.m) (frontier d.Ω) from
      fun _ hz => (hf _ (wall_off hd hz)).continuousAt.continuousWithinAt)
  refine ⟨|B| * |D| + 1,by positivity,fun z hz n hn s hs => ?_⟩
  have hg := (rate_pos hd).2 z (wall_off hd hz)
  have h := flux_normal hg (P.wall.phase_gradient hd P.eta P.cut.1 hz hn) d.m
  rw [df] at h
  rw [factor,h,mul_div_cancel_left₀ _ hg.ne',abs_mul,abs_neg]
  exact (mul_le_mul ((hB _ ⟨hs.1,hs.2.le⟩).trans (le_abs_self _))
    ((hD _ hz).trans (le_abs_self _)) (abs_nonneg _) (abs_nonneg _)).trans
      (le_add_of_nonneg_right zero_le_one)

lemma rate_lip (hd : Geometry d) :
    ∃ C > 0, ∀ z ∈ frontier d.Ω, ∀ n, Outward d.Ω z n → ∀ s ∈ Ico 0 P.b,
      |rate d (z-s • n)-rate d z| ≤ C * s := by
  have hd' := (rate_pos hd).1
  have hf : ContinuousOn (fderiv ℝ (rate d)) (rim d P.b) := fun _ hx =>
    ((hd' _ (P.rim_off hd hx)).continuousAt_fderiv (by simp)).continuousWithinAt
  obtain ⟨C,hC⟩ := (compact_rim hd P.b).exists_bound_of_continuousOn hf
  refine ⟨|C|+1,by positivity,fun z hz n hn s hs => ?_⟩
  have he := P.ray_segment hd hz hn hs
  have hh := (convex_segment z (z-s • n) (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (fun _ hx => (hd' _ (P.rim_off hd (he hx))).differentiableAt (by simp))
    (fun _ hx => hC _ (he hx)) (left_mem_segment ..) (right_mem_segment ..)
  rw [Real.norm_eq_abs,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,
    Real.norm_of_nonneg hs.1,normal_length hd hz hn,mul_one] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) hs.1)

lemma head_error (hd : Geometry d) (i : ℕ) :
    ∃ C > 0, ∀ h > 0, ∀ z ∈ frontier d.Ω, ∀ n, Outward d.Ω z n → ∀ s ∈ Ico 0 P.b,
      |logD i (fun t => P.leadingHead t (z-s • n)) h -
        logD i (fun t => boundaryTerm d P.χb t z n s) h| ≤ C*h^3 := by
  obtain ⟨V,hV,he⟩ := (Modes.wave 1 le_rfl 0).log_evolves i
  have hp := rate_pos hd
  obtain ⟨m,hm,hlo⟩ := compact_lower (compact_rim hd P.b) (p := rate d)
    (fun _ hx => (hp.1 _ (P.rim_off hd hx)).continuousAt.continuousWithinAt)
    (fun _ hx => hp.2 _ (P.rim_off hd hx))
  obtain ⟨D,hD,hli⟩ := P.rate_lip hd
  obtain ⟨A,hA,hfa⟩ := P.factor_bound hd
  obtain ⟨B,hB,hb⟩ := hV.rate_error hm hD
  refine ⟨A*B,by positivity,fun h hh z hz n hn s hs => ?_⟩
  have hm1 := hlo _ (P.ray_in hd hz hn hs)
  have hm2 := hlo z ⟨frontier_subset_closure hz,
    (infDist_zero_of_mem hz).trans_le P.cut.1.le⟩
  have ht := eps_pos hh
  have hu := hb _ _ _ _ hm1 hm2 hs.1 ht (hli _ hz _ hn _ hs)
  rw [P.lead_eq hd hz hn hs,P.boundary_eq,he _ _ _ hh,he _ _ _ hh,eMode,eMode,
    ← mul_sub,abs_mul,abs_mul,abs_of_pos ht,eps_sq hh]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (hfa _ hz _ hn _ hs) ht.le)
    hu (abs_nonneg _) (by positivity)).trans (by ring_nf; exact le_rfl)

end Layout

end Corner.RefBuild
