module
public import Resonant.Reference.Sampling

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

lemma small_rpow (hb : 0 < b) :
    Tendsto (fun h : ℝ => h^b) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa [Real.zero_rpow hb.ne'] using ht.rpow_const (Or.inr hb.le)

lemma compact_upper {p : Field N} (hc : IsCompact K) (hp : ContinuousOn p K) :
    ∃ C > 0, ∀ x ∈ K, p x ≤ C := by
  obtain ⟨C,ht⟩ := hc.exists_bound_of_continuousOn hp
  refine ⟨|C|+1,by positivity,fun x hx => ?_⟩
  exact (le_abs_self _).trans ((ht x hx).trans
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))

lemma compact_lower {p : Field N} (hc : IsCompact K) (hp : ContinuousOn p K)
    (h : ∀ x ∈ K, 0 < p x) : ∃ c > 0, ∀ x ∈ K, c ≤ p x := by
  rcases K.eq_empty_or_nonempty with he|he
  · exact ⟨1,one_pos,by simp [he]⟩
  obtain ⟨x,hx,hm⟩ := hc.exists_isMinOn he hp
  exact ⟨_,h x hx,fun _ hy => hm hy⟩

lemma ray_nat (hk : K ⊆ O) (hc : IsCompact K) (hy : Order O σ i Y) :
    ∃ C > 0, ∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → |Y x (σ*t)| ≤ C * (1+t^i) := by
  have hu : ContinuousOn (fun z : E N × ℝ => Y z.1 (σ*z.2)) (K ×ˢ Icc 0 1) := by
    rintro ⟨x,t⟩ ⟨hx,_⟩
    exact ((hy.reg x (hk hx) (σ*t)).comp (f := fun z : E N × ℝ => (z.1,σ*z.2)) (x,t)
      (contDiffAt_fst.prodMk (contDiffAt_const.mul contDiffAt_snd))).continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := (hc.prod isCompact_Icc).exists_bound_of_continuousOn hu
  obtain ⟨C,hC,hb⟩ := hy.ray hk hc
  refine ⟨max C B,lt_max_of_lt_left hC,fun x hx t ht => ?_⟩
  rcases le_total t 1 with he|he
  · exact (hB (x,t) ⟨hx,ht,he⟩).trans ((le_max_right ..).trans
      (le_mul_of_one_le_right (le_max_of_le_left hC.le) (by simp [ht])))
  have h := hb t he x hx
  rw [zpow_natCast] at h
  exact h.trans (mul_le_mul (le_max_left ..) (by simp) (by positivity) (le_max_of_le_left hC.le))

lemma scan_nat (ho : IsOpen O) (hk : K ⊆ O) (hc : IsCompact K) (hr : Smooth O ρ)
    (hb : 0 < b) (hσ : Side σ) (hs : ∀ x ∈ K, 0 ≤ σ * ρ x)
    (hy : NormalODE.Symbol O σ i Y) :
    Est K b (-b * i) (scan b ρ Y) := by
  refine scan_bound ho hk hc hr hσ hy hb.le (fun _ => -b*i) (fun _ => by linarith) ?_
  intro m hm Z hz
  obtain ⟨C,hC,hz⟩ := ray_nat hk hc (hz.mono hm)
  obtain ⟨B,hB,hr'⟩ := compact_upper hc (p := fun x => (σ * ρ x)^i)
    ((continuousOn_const.mul (fun x hx => (hr x (hk hx)).continuousAt.continuousWithinAt :
      ContinuousOn ρ K)).pow _)
  refine ⟨C * (1+B),by positivity,?_⟩
  filter_upwards [small] with h hh x hx
  have ht := Real.rpow_pos_of_pos hh.1 b
  have hf := hz x hx (σ * ρ x / h^b) (div_nonneg (hs x hx) ht.le)
  rw [← mul_div_assoc, hσ.twice,div_pow] at hf
  refine hf.trans ?_
  rw [Real.rpow_mul_natCast hh.1.le,Real.rpow_neg hh.1.le,inv_pow,mul_assoc,← div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ hC.le
  have hx1 : (h^b)^i ≤ 1 := pow_le_one₀ ht.le (Real.rpow_le_one hh.1.le hh.2.le hb.le)
  rw [← le_sub_iff_add_le,← sub_div]
  exact (one_le_div (pow_pos ht i)).mpr (by linarith [hr' _ hx])

lemma scan_away (ho : IsOpen O) (hk : K ⊆ O) (hc : IsCompact K) (hr : Smooth O ρ)
    (hb : 0 < b) (hσ : Side σ) (hs : ∀ x ∈ K, 0 < σ * ρ x)
    (hy : NormalODE.Symbol O σ m Y) :
    Est K 0 (-b * m) (scan b ρ Y) := by
  refine scan_bound ho hk hc hr hσ hy le_rfl (fun n => -b*n) (fun n => by push_cast; linarith) ?_
  intro n _ Z hz
  have hp : ContinuousOn (fun x => σ * ρ x) K := continuousOn_const.mul
    (fun x hx => (hr x (hk hx)).continuousAt.continuousWithinAt : ContinuousOn ρ K)
  obtain ⟨c,hc',hlo⟩ := compact_lower hc hp hs
  obtain ⟨B,hB,hhi⟩ := compact_upper hc (p := fun x => (σ * ρ x)^n)
    (hp.zpow₀ n fun x hx => Or.inl (hs x hx).ne')
  obtain ⟨C,hC,hz⟩ := hz.ray hk hc
  refine ⟨C*B,by positivity,?_⟩
  filter_upwards [small,(small_rpow hb).eventually (gt_mem_nhds hc')] with h hh ht x hx
  have hu := Real.rpow_pos_of_pos hh.1 b
  have hf := hz (σ * ρ x / h^b) ((one_le_div hu).mpr (le_trans (le_of_lt ht) (hlo _ hx))) x hx
  rw [← mul_div_assoc,hσ.twice,div_zpow] at hf
  refine hf.trans ?_
  rw [Real.rpow_mul_intCast hh.1.le,Real.rpow_neg hh.1.le,inv_zpow,mul_assoc,← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hhi _ hx)
    (zpow_pos hu n).le) hC.le

end Corner.RefBuild
