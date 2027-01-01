module
public import Resonant.Zoom.Scale

@[expose] public noncomputable section
namespace Corner.Zoom
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical Up
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u V : Field N} {F Φ : E N → E N}
variable {ι : Type} {l : Filter ι} {A B P Q : ι → Field N}
variable {p q : ProjX N} {pᵢ : ι → ProjX N}
variable {z : ι → E N} {w : ι → Fin n → E N} {t : Fin n → E N}



def dir (v : E N) (f : Field N) : ℕ → Field N
  | 0 => f
  | n+1 => D (dir v f n) v

lemma dir_reg (hf : ContDiff ℝ ∞ f) (v : E N) (n) :
    ContDiff ℝ ∞ (dir v f n) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact contDiff_iff_contDiffAt.mpr fun _ => D_inf ih.contDiffAt _

def trans (v : E N) (s : ℝ) (f : Field N) : Field N := fun x => f (x+s • v) - f x

lemma dir_trans (hf : ContDiff ℝ ∞ f) (s : ℝ) (v : E N) (n) :
    dir v (trans v s f) n = trans v s (dir v f n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he := (dir_reg hf v n).differentiable (by simp)
    funext x
    rw [dir,ih,dir]
    unfold trans D
    have h₁ : DifferentiableAt ℝ (fun z => dir v f n (z+s • v)) x :=
      (he.comp (differentiable_id.add_const (s • v))) x
    rw [fderiv_fun_sub h₁ (he x),
      fderiv_comp_add_right,sub_apply]

lemma along_zero (hf : ContDiff ℝ ∞ f) (hz : ∀ x, D f v x = 0) (x : E N) (t : ℝ) :
    f (x+t • v) = f x := by
  have h (s : ℝ) : HasDerivAt (fun r : ℝ => f (x+r • v)) 0 s := by
    have he : HasDerivAt (fun r : ℝ => x+r • v) v s := by
      simpa using ((hasDerivAt_id' s).smul_const v).const_add x
    rw [← hz (x+s • v)]
    exact (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ he
  simpa using is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt)
    (fun s => (h s).deriv) t 0

lemma along_bounded (hf : ContDiff ℝ ∞ f) {C : ℝ} (hb : ∀ x, |f x| ≤ C)
    (hz : ∀ x, dir v f n x = 0) (x : E N) (t : ℝ) :
    f (x+t • v) = f x := by
  induction n generalizing f C x t with
  | zero => exact (hz _).trans (hz _).symm
  | succ n ih =>
    have hq : ContDiff ℝ ∞ (trans v t f) :=
      (hf.comp (contDiff_id.add contDiff_const)).sub hf
    have hk : ∀ x, dir v (trans v t f) n x = 0 := by
      rw [dir_trans hf]
      exact fun y => sub_eq_zero.mpr (along_zero (dir_reg hf v n) hz y t)
    have hu := ih hq (C := C+C) (fun y => (abs_sub ..).trans (add_le_add (hb _) (hb _))) hk
    let a := f (x+t • v) - f x
    have he (k : ℕ) : f (x+((k:ℝ)*t) • v) - f x = k*a := by
      induction k with
      | zero => simp
      | succ k hk =>
        have hm := hu x ((k:ℝ)*t)
        unfold trans at hm
        rw [Nat.cast_succ,add_mul,one_mul,add_smul,← add_assoc]
        unfold a at *
        linarith
    apply sub_eq_zero.mp
    by_contra hn
    have ha : 0 < |a| := abs_pos.mpr hn
    obtain ⟨k,hk⟩ := exists_nat_gt ((C+C)/|a|)
    have hle := (abs_sub _ _).trans (add_le_add (hb (x+((k:ℝ)*t) • v)) (hb x))
    rw [he,abs_mul,Nat.abs_cast] at hle
    exact hle.not_gt ((div_lt_iff₀ ha).mp hk)

lemma D_zero (hf : ContDiff ℝ ∞ f) {C : ℝ} (hb : ∀ x, |f x| ≤ C)
    (hz : ∀ x, dir v f n x = 0) (x : E N) : D f v x = 0 := by
  have he : HasDerivAt (fun r : ℝ => x+r • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have hl := (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 he
  have hu : (f ∘ fun r : ℝ => x+r • v) = fun _ => f x :=
    funext (along_bounded hf hb hz x)
  have eq := hl.deriv
  rw [hu,deriv_const'] at eq
  simpa [D] using eq.symm

end Corner.Zoom

