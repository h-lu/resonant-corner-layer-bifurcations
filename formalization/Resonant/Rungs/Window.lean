module
public import Resonant.Rungs.Path
public import Resonant.OpTime.Levels

@[expose] public noncomputable section
namespace Corner.Rungs
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P Q : Problem S} {R : Resolution P} {D : Resolution Q}
  {u w y : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
open Strip Rayleigh
variable {q p : Meridian.Index} {l : ℤ} {σ : Bool} {f g : Wave}
  {δ₀ γ η d z x : ℝ} {W : Submodule ℂ (graph S.A)}


def cell (v : Normal) (M : Cylinder) (h : ℝ) (n m : ℕ) := bulk v M h n + (h*m)^2

def radius (S : Scale) (γ : ℝ) := γ + |S.d|

lemma radius_pos (G : Ground v S γ) : 0 < radius S γ :=
  add_pos_of_pos_of_nonneg G.pos (abs_nonneg _)

lemma capped (hr : Relative S M h δ) (hd : δ ≤ 1) (G : Ground v S γ)
    (ht : t ∈ Icc (0:ℝ) 1)
    (ho : Rayleigh.Ordered (family S M h t m) (modeIndex n σ - 1) a) :
    min γ (cell v M h n m) ≤ a + δ * radius S γ := by
  have he : min γ (cell v M h n m) ≤ min γ (bulk v M h n) + (h*m)^2 := by
    rcases le_total γ (bulk v M h n) with hi|hi
    · rw [min_eq_left hi]
      exact (min_le_left ..).trans (le_add_of_nonneg_right (sq_nonneg _))
    rw [min_eq_right hi]
    exact min_le_right ..
  have hb : min γ (bulk v M h n) + S.d ≤ radius S γ :=
    add_le_add (min_le_left ..) (le_abs_self _)
  linarith only [he,hr.lower ht hd G ho,mul_le_mul_of_nonneg_left hb hr.1]

lemma close (hr : Relative S M h δ) (hd : δ ≤ 1) (G : Ground v S γ)
    (ht : t ∈ Icc (0:ℝ) 1)
    (ho : Rayleigh.Ordered (family S M h t m) (modeIndex n σ - 1) a)
    (hx : cell v M h n m ≤ γ) :
    |a - cell v M h n m| ≤ δ * radius S γ := by
  have he := capped hr hd G ht ho
  rw [min_eq_right hx] at he
  have hb : bulk v M h n + S.d ≤ radius S γ :=
    add_le_add ((le_add_of_nonneg_right (sq_nonneg _)).trans hx) (le_abs_self _)
  rw [abs_le]
  refine ⟨by linarith only [he],?_⟩
  unfold cell
  linarith only [hr.upper ht G ho,mul_le_mul_of_nonneg_left hb hr.1]

structure Window (v : Normal) (S : Scale) (M : Cylinder) (L : Levels) (γ h δ : ℝ) : Prop where
  ground : Ground v S γ
  valid : Valid M h
  rel : Relative S M h δ
  tiny : δ ≤ 1
  narrow : δ * radius S γ ≤ γ/8
  small : |h * avg (betaZero v M)| ≤ γ/8
  ordered : ∀ n m s, COrdered v M h m (modeIndex n s) (L h n m s)

lemma Window.read (D : Window v S M L γ h δ) (n m : ℕ) (s : Bool) :
    Rayleigh.Ordered (family S M h 1 m) (modeIndex n s - 1) (L h n m s) := by
  rw [endpoint]
  exact OpTime.ordered D.ground.potential D.valid (D.ordered n m s)

lemma Window.near (D : Window v S M L γ h δ) (hc : c ≤ γ/8)
    (hn : NearEnergy v M L c h n m) : |cell v M h n m| ≤ γ/4 := by
  rcases hn.2 with hn|⟨s,hs⟩
  · change |cell v M h n m + h * avg (betaZero v M)| ≤ c at hn
    exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp hn,abs_le.mp D.small,hc])
  have he := capped D.rel D.tiny D.ground (right_mem_Icc.mpr zero_le_one) (D.read n m s)
  have ht : cell v M h n m ≤ γ/4 := (min_le_iff.mp
    (he.trans (show _ ≤ γ/4 by linarith only [hc,D.narrow,abs_le.mp hs]))).resolve_left
      (by linarith only [D.ground.pos])
  have hu := close D.rel D.tiny D.ground (right_mem_Icc.mpr zero_le_one) (D.read n m s)
    (ht.trans (by linarith only [D.ground.pos]))
  exact abs_le.mpr ⟨by linarith only [hc,D.narrow,abs_le.mp hs,abs_le.mp hu],ht⟩


end Corner.Rungs
