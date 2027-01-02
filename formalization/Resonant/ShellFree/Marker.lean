module
public import Resonant.ShellFree.Outer

@[expose] public noncomputable section
namespace Corner.ShellFree
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Shell
variable {g : E N ≃ₗᵢ[ℝ] E N} {u f : Field N} {B θ : ℝ} {M : ℕ}

def bump : ContDiffBump (27/20 : ℝ) := ⟨1/40,1/20,by norm_num,by norm_num⟩

def radii (N : ℕ) (i : Fin N) : ℝ :=
  (Set.Infinite.natEmbedding _ (Ioo_infinite (show (27:ℝ)/20 < 11/8 by norm_num)) i.val).val

lemma radii_mem (i : Fin N) : radii N i ∈ Ioo (27/20 : ℝ) (11/8) :=
  (Set.Infinite.natEmbedding _ (Ioo_infinite (show (27:ℝ)/20 < 11/8 by norm_num)) i.val).property

lemma radii_inj : Function.Injective (radii N) := by
  intro i j he
  apply Fin.ext
  exact (Set.Infinite.natEmbedding _ (Ioo_infinite (show (27:ℝ)/20 < 11/8 by norm_num))).injective
    (Subtype.ext he)

def factor (i : Fin N) (t : ℝ) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, (t - radii N j)

def mark (x : E N) : ℝ := bump ‖x‖ * ∑ i, factor i ‖x‖ * x i

lemma factor_diag (i : Fin N) : factor i (radii N i) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  exact fun j hj => sub_ne_zero.mpr (radii_inj.ne (Finset.mem_erase.mp hj).1.symm)

lemma factor_off {i j : Fin N} (h : j ≠ i) : factor j (radii N i) = 0 :=
  Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h.symm,Finset.mem_univ _⟩) (sub_self _)

lemma smooth : Smooth (shell N).closed mark := by
  intro x hx
  have hs : ContDiffAt ℝ ∞ (fun x : E N => ‖x‖) x := contDiffAt_id.norm ℝ (closed_ne hx)
  refine (bump.contDiff.contDiffAt.comp x hs).mul (ContDiffAt.sum fun i _ => ?_)
  have ht : ContDiffAt ℝ ∞ (fun x : E N => factor i ‖x‖) x :=
    contDiffAt_prod fun _ _ => hs.sub contDiffAt_const
  exact ht.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt

lemma off (hx : x ∉ outer N) : mark x = 0 := by
  unfold mark
  refine mul_eq_zero_of_left (bump.zero_of_le_dist ?_) _
  rw [Real.dist_eq]
  change (1:ℝ)/20 ≤ _
  by_contra! he
  exact hx ⟨by linarith [(abs_lt.mp he).1],by linarith [(abs_lt.mp he).2]⟩

lemma read {i : Fin N} (hx : ‖x‖ = radii N i) :
    mark x = factor i (radii N i) * x i := by
  have hr : bump (radii N i) = 1 := by
    apply bump.one_of_mem_closedBall
    rw [mem_closedBall,Real.dist_eq]
    obtain ⟨hl,hu⟩ := radii_mem i
    change _ ≤ (1:ℝ)/40
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [mark,hx,hr,one_mul]
  exact Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
    (fun j _ hn => by rw [factor_off hn,zero_mul])

theorem separates : Distinguishes (mark (N := N)) := by
  intro g hg x
  have hu : ∀ z ∈ sphere N, g z = z := by
    intro z hz
    ext i
    obtain ⟨hl,hr⟩ := radii_mem i
    have hp : 0 < radii N i := by linarith
    have he : ‖radii N i • z‖ = radii N i := by
      rw [norm_smul,unit_iff.mp hz,Real.norm_of_nonneg hp.le,mul_one]
    have ht : radii N i • z ∈ outer N := by
      exact ⟨by rw [he]; linarith,by rw [he]; linarith⟩
    have hw := hg _ ht
    rw [read ((g.norm_map _).trans he),read he,map_smul] at hw
    simp only [PiLp.smul_apply,smul_eq_mul] at hw
    exact mul_left_cancel₀ hp.ne' (mul_left_cancel₀ (factor_diag i) hw)
  by_cases hx : x = 0
  · simp [hx]
  calc
    g x = g (‖x‖ • direction x) := by rw [radial hx]
    _ = x := by rw [map_smul,hu _ (direction_mem hx),radial hx]

lemma distinguishes (ha : a ≠ 0) (he : EqOn p (a • mark) (outer N)) : Distinguishes p := by
  intro g hg
  apply separates g
  intro x hx
  have h := hg x hx
  rw [he (outer_map g hx),he hx] at h
  exact mul_left_cancel₀ ha h

end Corner.ShellFree
