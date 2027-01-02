module
public import Resonant.Rungs.Arc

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


lemma directed (F : Arc S M h δ) (hs : s ∈ Icc (0:ℝ) 1)
    (h₁ : Rayleigh.Ordered (family S M h s m) i a)
    (h₂ : Rayleigh.Ordered (family S M h t m) i b) :
    b - a ≤ |t-s| * δ * (2 * (a + S.d)) := by
  obtain ⟨P,R,hp,rfl⟩ := h₁
  obtain ⟨Q,D,hq,rfl⟩ := h₂
  obtain ⟨u,hu,hb,ha⟩ := cross R D i
  rw [← hp] at ha
  rw [← hq] at hb
  have hw : weight M h u ≤ 2 * (R.val i + S.d) * Rayleigh.mass u := by
    linarith only [ha,F.controls hs u m]
  have he : (t-s) * energy (patch S M h) u ≤
      |t-s| * δ * (2 * (R.val i + S.d)) * Rayleigh.mass u := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    have hd := mul_le_mul_of_nonneg_left (F.rel.diag u) (abs_nonneg (t-s))
    rw [← mul_assoc] at hd
    exact hd.trans ((mul_le_mul_of_nonneg_left hw (mul_nonneg (abs_nonneg _) F.rel.1)).trans_eq (by ring))
  apply le_of_mul_le_mul_right _ (mass_pos hu)
  rw [along] at ha hb
  linarith only [ha,hb,he]

lemma travel (G : Ground v S γ) (F : Arc S M h δ) (hs : s ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) (hn : bulk v M h n ≤ γ)
    (h₁ : Rayleigh.Ordered (family S M h s 0) (modeIndex n σ - 1) a)
    (h₂ : Rayleigh.Ordered (family S M h t 0) (modeIndex n σ - 1) b) :
    |b-a| ≤ |t-s| * (4 * δ * radius S γ) := by
  have hd : δ ≤ 1 := F.small.trans (by norm_num)
  have he : bulk v M h n + S.d ≤ radius S γ := add_le_add hn (le_abs_self _)
  have hx {r a : ℝ} (hr : r ∈ Icc (0:ℝ) 1)
      (ho : Rayleigh.Ordered (family S M h r 0) (modeIndex n σ - 1) a) :
      2 * (a + S.d) ≤ 4 * radius S γ := by
    have hu := F.rel.upper hr G ho
    simp only [Nat.cast_zero,mul_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero] at hu
    linarith only [hu,he,mul_le_mul_of_nonneg_left he F.rel.1,
      mul_le_mul_of_nonneg_right hd (radius_pos G).le]
  have hk := mul_nonneg (abs_nonneg (t-s)) F.rel.1
  have hf := directed F ht h₂ h₁
  rw [abs_sub_comm s t] at hf
  rw [abs_le]
  constructor
  · linarith only [hf,mul_le_mul_of_nonneg_left (hx ht h₂) hk]
  · linarith only [directed F hs h₁ h₂,mul_le_mul_of_nonneg_left (hx hs h₁) hk]

def Arc.resolution (F : Arc S M h δ) (ht : t ∈ Icc (0:ℝ) 1) : Resolution (F.problem ht 0) :=
  Classical.choice (resolve _)

lemma Arc.order (F : Arc S M h δ) (ht : t ∈ Icc (0:ℝ) 1) (i : ℕ) :
    Rayleigh.Ordered (family S M h t 0) i ((F.resolution ht).val i) :=
  ⟨_,F.resolution ht,rfl,rfl⟩


end Corner.Rungs
