module
public import Resonant.Slow.Uniform

@[expose] public noncomputable section
namespace Corner.Slow
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 400000
open Physical Outside NormalODE RefBuild
variable {N : ℕ} {d : Data N} {D K O S : Set (E N)} {v : Normal} {U V : Family N}
  {x y z : E N} {ψ f g : Field N} {χ η w : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ}
  {p : Pulses N} {T : Collar d} {i k n j : ℕ} {m : ℤ}
  {W Y : Coeff N} {F G Z₀ : E N → Line} {M : Annulus.Frame d D ρ}
variable {B Z₁ : Coeff N}

namespace SeriesBound
variable (hy : SeriesBound T K Y) (q : Patch d D T K)
include hy q

lemma smooth (n : ℕ) (h : ℝ) : ContDiff ℝ ∞ (innerSum T.ρ Y n h) :=
  ContDiff.sum (s := Finset.range (n+1)) fun i _ => (contDiff_const (c := h^i)).mul ((hy i).smooth q h)

lemma uniform (n : ℕ) : Uniform (fun _ => univ) 0 (innerSum T.ρ Y n) :=
  Uniform.trunc (A := fun i h => sample T.ρ h (Y i)) (fun i => (hy i).uniform q) n

lemma tail (n k : ℕ) :
    Uniform (fun h => (Locality.coreTube d D h)ᶜ) k (innerSum T.ρ Y n) :=
  Uniform.trunc (A := fun i h => sample T.ρ h (Y i)) (fun i => (hy i).outside q k) n

lemma lead (n : ℕ) :
    Uniform (fun _ => univ) 1 (fun h x => innerSum T.ρ Y n h x - sample T.ρ h (Y 0) x) := by
  simp only [innerSum,trunc,Finset.sum_range_succ',pow_zero,one_mul,
    RefBuild.value,sample,add_sub_cancel_right]
  refine Uniform.sum (f := fun i h x => h^(i+1) * sample T.ρ h (Y (i+1)) x) fun i _ => ?_
  obtain ⟨C,hC,hb⟩ := (hy (i+1)).bound q
  refine ⟨C,hC,fun h hh x _ => ?_⟩
  dsimp only [sample]
  rw [abs_mul,abs_of_nonneg (pow_nonneg hh.1.le _),mul_comm C]
  exact mul_le_mul (pow_le_pow_of_le_one hh.1.le hh.2 (by omega)) (hb ..)
    (abs_nonneg _) (pow_nonneg hh.1.le _)

lemma off (hx : x ∉ K) (n : ℕ) (h : ℝ) : innerSum T.ρ Y n h =ᶠ[𝓝 x] 0 := by
  filter_upwards [q.compact.isClosed.isOpen_compl.eventually_mem hx] with y hy'
  rw [innerSum,trunc,Pi.zero_apply]
  exact Finset.sum_eq_zero fun i _ => by
    rw [RefBuild.value,(hy i).off _ hy',Pi.zero_apply,mul_zero]

lemma classical (n : ℕ) (h : ℝ) : ClassicalField d (innerSum T.ρ Y n h) := by
  refine ⟨fun _ _ => (hy.smooth q n h).contDiffAt.of_le (by simp),?_⟩
  intro x hx ν _
  have hn : x ∉ K := fun h => hx.2 (by rw [q.geo.isOpen.interior_eq]; exact q.domain h)
  rw [(hy.off q hn n h).fderiv_eq]
  simp

lemma remainder_bound (hw : RefBuild.Tube v d D T W) (n : ℕ) :
    Uniform (fun _ => univ) 0 (remainder T W Y n) := by
  let A : ℕ → ℕ → Family N := fun i j h x =>
    if n < i+j then h^(i+j-(n+1)) * (sample T.ρ h (Y i) x * sample T.ρ h (W j) x) else 0
  have ha (i j : ℕ) : Uniform (fun _ => univ) 0 (A i j) := by
    unfold A
    split_ifs
    · have hr := ((hy i).mul (Inner.bound hw j) (region_open T)).uniform q
      simpa only [sample,Pi.mul_apply,mul_comm (W j _ _)] using hr.power (i+j-(n+1))
    exact Uniform.zero ..
  have ha' := Uniform.sum (I := Finset.range (n+1))
    (f := fun i h x => ∑ j ∈ Finset.range (n+1), A i j h x)
    (fun i _ => Uniform.sum (f := A i) (fun j _ => ha i j))
  have hm := ((hy n).mixed (region_open T) q.compact.isClosed (coord_smooth T)).uniform q
  have hs (i) := ((hy i).slow (region_open T) q.compact.isClosed).uniform q
  have hd : Uniform (fun _ => univ) 0 (fun h x => delay (horizontalSeq Y x (T.ρ x/h)) n) := by
    unfold delay
    split_ifs
    · exact Uniform.zero ..
    exact hs (n-1)
  have hl := (hs n).power 1
  simp only [pow_one] at hl
  exact ((((Uniform.const _ 2).factor ha').sub hm).sub hd).sub hl

end SeriesBound


end Corner.Slow
