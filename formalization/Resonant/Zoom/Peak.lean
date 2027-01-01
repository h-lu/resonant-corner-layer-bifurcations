module
public import Resonant.Zoom.Flat

@[expose] public noncomputable section
namespace Corner.Zoom
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical Up
open scoped Classical ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e a : E N} {r s : ℝ} {f g u : Field N} {Φ : E N → E N}
variable {ι : Type} {l : Filter ι} {A P Q : ι → Field N}

open Outside
variable {U : Ultrafilter ι} {b a : ι → E N} {r h c : ι → ℝ}

variable {B θ : ℝ} {M : ℕ}

variable {v : Normal} {κ C ρ : ℝ} {W : Line} {D' : Set (E N)} {R : Family N}



open Nonlinear

lemma boundary_lap (hd : Geometry d) (hx : x ∈ frontier d.Ω)
    (hf : ClassicalField d f) (hm : IsMaxOn f d.closed x) : Lap f x ≤ 0 := by
  by_contra! h
  have h0 := frontier_subset_closure hx
  obtain ⟨b,hb,hz,hs,hg,hN⟩ := barrier hd hx
  obtain ⟨g,hg',he,hsupp⟩ := localize ((lap_contAt (hf.1 _ h0)).eventually
    (Ioi_mem_nhds (half_lt_self h)))
  let q := g*b
  have hq : ContDiff ℝ 2 q := (hg'.of_le (by simp)).mul hb
  have hq' : q =ᶠ[𝓝 x] b := he.mono fun y hy => by simp [q,hy]
  obtain ⟨C,hC⟩ := hd.compact.exists_bound_of_continuousOn
    (lap_cont (d := d) (fun _ _ => hq.contDiffAt))
  have hp : 0 < C+1 := by linarith [(norm_nonneg _).trans (hC x h0)]
  let t := (Lap f x/2) / (C+1)
  have ht : 0 < t := div_pos (half_pos h) hp
  let A := f - t • q
  have ha (y) (hy : y ∈ d.closed) : ContDiffAt ℝ 2 A y :=
    (hf.1 y hy).sub (contDiffAt_const.smul hq.contDiffAt)
  have hd' : fderiv ℝ A x (_root_.gradient b x) < 0 := by
    have h₁ := (hf.1 x h0).differentiableAt (by decide)
    have h₂ := hq.differentiable (by decide) x
    rw [show A = f - t • q from rfl,fderiv_sub h₁ (h₂.const_smul t),sub_apply,hN f hf.2,
      fderiv_const_smul h₂,smul_apply,smul_eq_mul,hq'.fderiv_eq]
    exact sub_neg.mpr (mul_pos ht (grad_dir_pos hg))
  obtain ⟨y,hy,hxy⟩ := inward_improves (hb.differentiable (by decide) x) hs (hz x hx) hg
    ((ha x h0).differentiableAt (by decide)) hd'
  obtain ⟨w,hw,hw'⟩ := hd.compact.exists_isMaxOn ⟨y,subset_closure hy⟩
    (show ContinuousOn A d.closed from fun z hh => (ha z hh).continuousAt.continuousWithinAt)
  have hh : f x < A w := by
    rw [← (show A x = f x by simp [A,q,hz x hx])]
    exact hxy.trans_le (hw' (subset_closure hy))
  have hne : q w ≠ 0 := fun hz => hh.not_ge (by simpa only [A,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,hz,mul_zero,sub_zero] using (show f w ≤ f x from hm hw))
  have hwO : w ∈ d.Ω := by
    by_contra hwO
    have h' : w ∈ frontier d.Ω := hd.isOpen.frontier_eq.symm ▸ ⟨hw,hwO⟩
    exact hne (by simp [q,hz w h'])
  have hmax : IsLocalMax A w := by
    filter_upwards [hd.isOpen.mem_nhds hwO] with z hz
    exact hw' (subset_closure hz)
  have hl := lap_nonpos (ha w hw) hmax
  have hl' : Lap A w = Lap f w - t * Lap q w := by
    exact ((hf.1 w hw).laplacian_sub (show ContDiffAt ℝ 2 (t • q) w from
      contDiffAt_const.smul hq.contDiffAt)).trans (congrArg (Lap f w - ·) (lap_mul t hq.contDiffAt))
  have hle : Lap q w ≤ C := (le_abs_self _).trans (by
    simpa [Real.norm_eq_abs] using hC w hw)
  have hlt : t * Lap q w < Lap f x / 2 :=
    (mul_lt_mul_of_pos_left (show Lap q w < C+1 by linarith) ht).trans_eq
      (div_mul_cancel₀ _ hp.ne')
  have hw' : Lap f x / 2 < Lap f w := hsupp w (subset_tsupport _ (fun he =>
    hne (by simp [q,he])))
  linarith

lemma peak_lap (hd : Geometry d) (hx : x ∈ d.closed) (hf : ClassicalField d f)
    (hm : IsMaxOn f d.closed x) : Lap f x ≤ 0 := by
  by_cases h : x ∈ d.Ω
  · apply lap_nonpos (hf.1 x hx)
    filter_upwards [hd.isOpen.mem_nhds h] with y hy
    exact hm (subset_closure hy)
  exact boundary_lap hd (hd.isOpen.frontier_eq.symm ▸ ⟨hx,h⟩) hf hm



lemma times_classical (hf : ClassicalField d f) (s : ℝ) :
    ClassicalField d (fun z => s*f z) := by
  refine ⟨fun x hx => contDiffAt_const.mul (hf.1 x hx),?_⟩
  intro x hx v hv
  rw [fd_mul,smul_apply,hf.2 _ hx _ hv,smul_zero]

lemma peak_product (hd : Geometry d) (hx : x ∈ d.closed) (hf : ClassicalField d f)
    (hm : ∀ y ∈ d.closed, |f y| ≤ |f x|) : f x * Lap f x ≤ 0 := by
  have hi : IsMaxOn (fun z => f x*f z) d.closed x := by
    intro z hz
    change f x*f z ≤ f x*f x
    refine (le_abs_self _).trans ?_
    rw [abs_mul,← pow_two,← sq_abs,pow_two]
    exact mul_le_mul_of_nonneg_left (hm z hz) (abs_nonneg _)
  have hh := peak_lap hd hx (times_classical hf _) hi
  rwa [lap_mul _ (hf.1 _ hx)] at hh

lemma solves_closed (hd : Geometry d) (hs : Solves d s f) (hx : x ∈ d.closed) :
    F d s f x = 0 := by
  have hf : ContinuousOn (F d s f) d.closed :=
    ((continuousOn_const.mul (lap_cont hs.2.1.1)).add
      (((classical_cont hs.2.1).sub (Barriers.mean_cont hd)).pow _)).sub
        ((Barriers.gap_cont hd).pow _)
  refine eq_closed hd hf (g := 0) continuousOn_const ?_ hx
  exact (ae_restrict_mem hd.isOpen.measurableSet).mono (fun z hz => hs.2.2 _ hz)

lemma split_eq (hd : Geometry d) (hs : Solves d s f) (hr : ClassicalField d (R s))
    (hx : x ∈ d.closed) :
    s^3 * Lap (f-R s) x =
      ((f x-d.p x)+(R s x-d.p x))*(f-R s) x + s^2*residual d R s x := by
  have he := solves_closed hd hs hx
  have h0 := hs.1
  rw [residual,mul_div_cancel₀ _ (by positivity : s^2 ≠ 0),Lap,
    (hs.2.1.1 _ hx).laplacian_sub (hr.1 _ hx)]
  simp only [F,Lap,Pi.sub_apply] at he ⊢
  linarith

end Corner.Zoom

