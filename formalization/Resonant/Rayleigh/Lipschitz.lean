module
public import Resonant.Rayleigh.Compare

@[expose] public noncomputable section
namespace Corner.Rayleigh
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P Q : Problem S} {R : Resolution P} {D : Resolution Q}
  {u w y : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε : ℝ} {M : Cylinder} {v : Normal} {L : Levels}


variable {G : Problem S}

lemma local_le (R : Resolution P) (D : Resolution Q) (E : Resolution G)
    (hd : ‖Q.T-P.T‖ ≤ P.coef/2) (n : ℕ) :
    E.val n - D.val n ≤ 3 * factor R n * ‖G.T-Q.T‖ := by
  obtain ⟨u,hne,h₁,h₂⟩ := cross D E n
  apply le_of_mul_le_mul_right _ (mass_pos hne)
  rw [sub_mul,mul_comm (3 * _),mul_assoc]
  exact (sub_le_sub h₁ h₂).trans ((diff_energy _ _ u).trans
    (mul_le_mul_of_nonneg_left (near_bound R D hd h₂) (norm_nonneg (G.T-Q.T))))

lemma local_dist (R : Resolution P) (D : Resolution Q) (E : Resolution G)
    (hd : dist Q.T P.T ≤ P.coef/2) (he : dist G.T P.T ≤ P.coef/2) (n : ℕ) :
    dist (D.val n) (E.val n) ≤ 3 * factor R n * dist Q.T G.T := by
  rw [dist_eq_norm Q.T P.T] at hd
  rw [dist_eq_norm G.T P.T] at he
  rw [Real.dist_eq,dist_eq_norm Q.T G.T,abs_sub_le_iff]
  exact ⟨local_le R E D he _,by rw [norm_sub_rev Q.T G.T]; exact local_le R D E hd _⟩

def Ordered (T : Op S) (n : ℕ) (a : ℝ) := ∃ P : Problem S, ∃ R : Resolution P,
  T = P.T ∧ a = R.val n

lemma Ordered.unique (ha : Ordered T n a) (hb : Ordered T n b) : a = b := by
  obtain ⟨P,R,rfl,rfl⟩ := ha
  obtain ⟨Q,D,he,rfl⟩ := hb
  have h := minmax R n
  rw [he] at h
  exact h.unique (minmax D n)

theorem lipschitz {Z : Type} [PseudoMetricSpace Z] {K : Set Z} {L : Z → ℝ} {F : Z → Op S}
    (hf : LocallyLipschitzOn K F) (hl : ∀ x ∈ K, Ordered (F x) n (L x)) :
    LocallyLipschitzOn K L := by
  intro z hz
  obtain ⟨P,R,he,_⟩ := hl z hz
  obtain ⟨B,U,hu,hb⟩ := hf hz
  let C : ℝ≥0 := ⟨3*factor R n,mul_nonneg (by norm_num) (pos_factor _ _)⟩
  have ht : ∀ᶠ x in 𝓝[K] z, dist (F x) P.T ≤ P.coef / 2 := by
    rw [← he]
    exact (hf.continuousOn z hz).eventually (closedBall_mem_nhds _ (half_pos P.pos))
  refine ⟨C*B,U ∩ K ∩ {x | dist (F x) P.T ≤ P.coef/2},
    inter_mem (inter_mem hu self_mem_nhdsWithin) ht,
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  obtain ⟨Q,D,hq,hx'⟩ := hl x hx.1.2
  obtain ⟨G,E,hg,hy'⟩ := hl y hy.1.2
  rw [hx',hy',NNReal.coe_mul,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hb.dist_le_mul _ hx.1.1 _ hy.1.1) C.coe_nonneg)
  have h₁ := hx.2
  have h₂ := hy.2
  simp only [mem_ofPred_eq,hq,hg] at h₁ h₂ ⊢
  exact local_dist R D E h₁ h₂ n

end Corner.Rayleigh
