module
public import Resonant.Shore.Chord

@[expose] public noncomputable section
namespace Corner.Shore
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Flatten RefBuild Mobile Coast
variable {N : ℕ} {d e : Data N} {x y z a n : E N} {u w f g p q : Field N}
  {i j k : ℕ} {ρ r s t C K ε : ℝ} {S : Set (Data N)}
  {Φ Ψ : E N → E N} {B : ℕ → Data N} {P Q : ℕ → E N → E N} {X Y : ℕ → E N}


def Chords (d : Data N) (C : ℝ) : Prop :=
  ∀ x ∈ frontier d.Ω, ∀ y ∈ frontier d.Ω, |⟪inward d x,y-x⟫| ≤ C * dist x y^2

lemma chords (hs : SmoothCompactData S) : ∃ C > 0, ∀ d ∈ S, Chords d C := by
  unfold Chords
  by_contra! hn
  choose B hb X hx Y hy hu using fun i : ℕ => hn (i+1) (by positivity)
  obtain ⟨σ,hσ,d,_,P,Q,H⟩ := extract hs hb
  obtain ⟨C,hC,h⟩ := along H
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hσ.tendsto_atTop
  obtain ⟨i,hi,he⟩ := (h.and (ht.eventually (eventually_ge_atTop C))).exists
  have h₁ := hi _ (hx (σ i)) _ (inward_out (H.valid i) (hx (σ i))) _ (hy (σ i))
  rw [inner_neg_left,abs_neg] at h₁
  exact (hu (σ i)).not_ge (h₁.trans
    (mul_le_mul_of_nonneg_right (he.trans (le_add_of_nonneg_right zero_le_one)) (sq_nonneg _)))

lemma Chords.lower (H : Chords d C) (hd : Geometry d) (hx : x ∈ frontier d.Ω)
    (hy : y ∈ frontier d.Ω) (ht : 2 * |t| * C ≤ 1/2) :
    t^2 + dist x y^2/2 ≤ dist (ray d x t) y ^ 2 := by
  have hu : t*⟪inward d x,y-x⟫ ≤ |t| * (C*dist x y^2) := (le_abs_self (t*⟪inward d x,y-x⟫)).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (H _ hx _ hy) (abs_nonneg _))
  have he : ray d x t - y = t • inward d x - (y-x) := by rw [ray]; abel
  rw [dist_eq_norm,dist_eq_norm,he,norm_sub_sq_real (t • inward d x),real_inner_smul_left,norm_smul,
    inward_norm hd hx,mul_one,Real.norm_eq_abs,sq_abs,norm_sub_rev y x]
  rw [dist_eq_norm] at hu
  linarith [mul_le_mul_of_nonneg_right ht (sq_nonneg ‖x-y‖)]

lemma Chords.coords (H : Chords d C) (hd : Geometry d) (hx : x ∈ frontier d.Ω)
    (ht : 2 * |t| * C ≤ 1/2) : RefBuild.coords d (ray d x t) = (x,t) := by
  let z := ray d x t
  obtain ⟨hy,he⟩ := foot_info hd z
  have hh := H.lower hd hx hy ht
  have hl : dist z (foot d z) ≤ |t| := he.symm.trans_le
    ((infDist_le_dist_of_mem hx).trans_eq (ray_dist hd hx t))
  have ha : x = foot d z := by
    apply dist_eq_zero.mp
    have hb := pow_le_pow_left₀ dist_nonneg hl 2
    rw [sq_abs] at hb
    nlinarith [dist_nonneg (x := x) (y := foot d z)]
  refine Prod.ext ha.symm ?_
  change depth d z = t
  rw [depth,← ha]
  dsimp only [z,ray]
  rw [add_sub_cancel_left,real_inner_smul_right,real_inner_self_eq_norm_sq,inward_norm hd hx,
    one_pow,mul_one]

end Corner.Shore
