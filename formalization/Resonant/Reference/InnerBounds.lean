module
public import Resonant.Reference.Polynomial
public import Resonant.Reference.Inside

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

variable {f g u w : Family N} {a b c L M : ℝ} {o : Option (Fin N)} {ι : Type}
variable {W : Coeff N} {l : ℕ} {A : ℕ → Family N} {e : Line}

lemma idx_le (i : ℕ) : idx i ≤ 1 := by
  match i with
  | 0 | 1 | _+2 => norm_num [idx]

lemma idx_succ (i : ℕ) : idx (i+1) ≤ 0 := by cases i <;> norm_num [idx]

def samples (ρ : Field N) (W : Coeff N) (i : ℕ) : Family N :=
  fun h => sample ρ h (W i)

lemma Inner.samples (hw : Inner v d O S ρ p q W) (ht : View O K ρ L) (i : ℕ) :
    Est K L (-1) (RefBuild.samples ρ W i) := ht.one ((hw.bound i).mono (idx_le i))

lemma Inner.remaining (hw : Inner v d O S ρ p q W) (ht : View O K ρ L) (i : ℕ) :
    Est K L 0 (RefBuild.samples ρ W (i+1)) := ht.zero ((hw.bound _).mono (idx_succ i))

lemma Inner.sum_est (hw : Inner v d O S ρ p q W) (ht : View O K ρ L) (l : ℕ) :
    Est K L (-1) (innerSum ρ W l) :=
  est_trunc (id_est K L) zero_le_one (hw.samples ht) l

lemma Inner.tube_est (hw : Inner v d O S ρ p q W) (ht : View O K ρ L)
    (hp : Smooth O d.p) (l : ℕ) : Est K L 0 (inside d ρ W l) :=
  (ht.fixed hp).plus ((id_est K L).times (hw.sum_est ht l) (by norm_num))

lemma Inner.incr (hw : Inner v d O S ρ p q W) (ht : View O K ρ L) (l : ℕ) :
    Est K L (l+2) (inside d ρ W (l+1) - inside d ρ W l) := by
  have h : Est K L (l+2) (fun h x => h * (innerSum ρ W (l+1) h x - innerSum ρ W l h x)) :=
    (id_est K L).times (est_incr (A := RefBuild.samples ρ W) (id_est K L) (hw.remaining ht l))
      (by push_cast; linarith)
  exact h.congr (near_on (subset_univ _) isOpen_univ fun _ _ _ _ => by
    simp [inside, mul_sub])

lemma Inner.leading (hw : Inner v d O S ρ p q W) (ht : View O K ρ L) (l : ℕ) :
    Est K L 2 (inside d ρ W l - inside d ρ W 0) := by
  have h : Est K L 2 (fun h x => h * (innerSum ρ W l h x - RefBuild.samples ρ W 0 h x)) :=
    (id_est K L).times (est_trunc_tail (A := RefBuild.samples ρ W) (id_est K L)
      zero_le_one (hw.remaining ht) l) (by norm_num)
  exact h.congr (near_on (subset_univ _) isOpen_univ fun _ _ _ _ => by
    simp [inside,innerSum,value,trunc,RefBuild.samples,sample,mul_sub])

lemma Inner.leftover_bound (hw : Inner v d O S ρ p q W) (ht : View O K ρ L)
    (hp : Smooth O d.p) (l : ℕ) : Est K L (-2) (leftover d ρ W l) := by
  have hh (i : ℕ) : Est K L (-1) (fun h x => horizontalSeq W x (ρ x/h) i) :=
    ht.one (slow_bound ht.op ((hw.bound _).mono (idx_le _)))
  have hm : Est K L 0 (fun h x => middleSeq ρ W x (ρ x/h) l) :=
    ht.zero ((mixed_bound ht.op ht.smooth (hw.bound l)).mono (by have := idx_le l; omega))
  have hs : Est K L 0 (fun _ x => initial (Lap d.p x) l) := by
    unfold initial
    split_ifs
    · exact ht.fixed (lap_smooth hp)
    exact zero_est K L _
  have hd : Est K L (-1) (fun h x => delay (horizontalSeq W x (ρ x/h)) l) := by
    unfold delay
    split_ifs
    · exact zero_est K L _
    exact hh _
  have ht' := est_top (id_est K L) zero_le_one (hw.samples ht) l
  exact (((ht'.lower (b := -2) (by norm_num)).minus ((hm.plus hs).lower (by norm_num))).minus
      (hd.lower (by norm_num))).minus ((id_est K L).times (hh l) (by norm_num))

lemma Inner.error (hw : Inner v d O S ρ p q W) (ht : View O K ρ L)
    (hp : Smooth O d.p) (hu : ∀ x ∈ O, speedSq ρ x = 1)
    (he : ∀ x ∈ O, d.q x = q x * ρ x) (l : ℕ) :
    Est K L (l-1) (Corner.residual d (inside d ρ W l)) := by
  refine ((pow_est K L (l+1)).times (hw.leftover_bound ht hp l)
    (c := l-1) (by push_cast; linarith)).congr (near_on ht.sub ht.op ?_)
  exact fun _ hh _ hx => (hw.residual ht.op ht.smooth hp hx (hu _ hx) (he _ hx) hh l).symm

end Corner.RefBuild
