module
public import Resonant.PulseTrace.Pull
public import Resonant.Zoom.Norm

@[expose] public noncomputable section
namespace Corner.PulseTrace
open Set Filter Topology Metric
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open RefBuild PulseScale
variable {N n i j k l : ℕ} {ι : Type} {K O S : Set (E N)} {x y : E N}
  {ρ p q : Field N} {a b c h r s t A B C : ℝ} {o : Option (Fin N)}
  {u v : Family N}
open PulseBatch
variable {f g w z : Batch ι N} {α : PulseBatch.Letter N} {e : ι}
open Outside Physical
variable {d : Data N} {T : Collar d} {P Q : ι → Field N} {D : Set (E N)}
  {m : ℕ} {U V : Family N} {χ : Line}
open PulseFlat Annulus
variable {p₀ : Pulses N} {γ : ℝ} {Y : Set (Field N)} {u₀ u₁ : Controls}
variable {J : Set (ℝ × E N)} {L : Layout d} {W : Coeff N} {ν : Normal} {η : Line}
open PulseIter
variable {G F : Batch ι N}
variable {X : Field N → Family N} {θ : Line} {δ : ℕ → ℝ}
open PulseEntry
variable {A₁ : ℝ → Field N} {f₁ : Line} {M : Field N → ℝ}
  {b₀ : Piece ν d D L W η K P Q U X}
open PulseTrace
open NormalODE

def projectD (d : Data N) (v : E N) (f : Batch ι N) : Batch ι N :=
  fun e t h y => fderiv ℝ (f e t h) y (project d y v)

lemma project_est (hd : Geometry d) (hf : Uniform d.surface a f) (v : E N) :
    Uniform d.surface a (projectD d v f) := by
  let P := fun (i : Fin N) y => project d y v i
  have hp (i) : Smooth d.surface (P i) :=
    fun x hx => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp x
      (pr_smooth (Zoom.normal_inf hd hx) v)
  have hh (i : Fin N) : Uniform d.surface a
      (PulseBatch.lift (fixed (P i)) * PulseBatch.act (some (some i)) f) :=
    (hf.act _).by_coeff (of_est (fixed_est hd.surface_compact (hp i))) (by simp)
  have he := Fast.sum (I := Finset.univ) fun i _ => hh i
  convert he using 1
  ext e t h y
  rw [projectD]
  conv_lhs => arg 2; rw [← decompose (project d y v)]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.mul_apply,smul_eq_mul]
  rfl

def framed (d : Data N) (v : Fin j → E N) (f : Batch ι N) : Batch ι N :=
  fun e t h y => NormalODE.frame d (f e t h) j y v

lemma framed_est (hd : Geometry d) (hf : Uniform d.surface a f) (v : Fin j → E N) :
    Uniform d.surface a (framed d v f) := by
  induction j with
  | zero => exact hf
  | succ j ih =>
    let B := fun (I : Fin j → Fin N) => wt d (fun a : Fin j => v a.succ) I
    have hb (I) : Smooth d.surface (B I) := fun _ hx => wt_smooth (Zoom.normal_inf hd hx) _ _
    let A := fun I : Fin j → Fin N => framed d (fun a => NormalODE.axis (I a)) f
    have ht (I : Fin j → Fin N) : Uniform d.surface a
        (PulseBatch.lift (fixed (B I)) * projectD d (v 0) (A I)) :=
      (project_est hd (ih _) _).by_coeff (of_est (fixed_est hd.surface_compact (hb I))) (by simp)
    have he := Fast.sum (I := Finset.univ) fun I _ => ht I
    convert he using 1
    ext e t h y
    rw [framed,frame_succ]
    simp only [Finset.sum_apply,Pi.mul_apply]
    rfl

lemma cov_est (hd : Geometry d) (hf : Uniform d.surface a f) (j : ℕ) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ e, ∀ y ∈ d.surface,
      covNorm d (f e 0 h) j y ≤ C*h^a := by
  choose C _ hc using fun I : Fin j → Fin N =>
    (framed_est hd hf (fun a => NormalODE.axis (I a))).decay.bound
  let r := ∑ I, C I ^ 2
  have hr : 0 ≤ r := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨Real.sqrt r + 1,by positivity,?_⟩
  filter_upwards [hf.ready,eventually_all.mpr hc,small] with h hs hb hh e y hy
  have h₀ := hh.1
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (Real.rpow_nonneg h₀.le a))
  rw [covNorm,Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt hr]
  unfold r
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun I _ => ?_
  rw [← mul_pow,frame_cov _ ((Zoom.normal_inf hd hy).of_le (by simp))
    ((at_x (slice (hs e 0 y hy))).of_le (by simp))]
  exact sq_le_sq.mpr ((hb I e y hy).trans (le_abs_self _))


end Corner.PulseTrace
