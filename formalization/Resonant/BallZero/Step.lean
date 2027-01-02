module
public import Resonant.BallZero.Boundary

@[expose] public noncomputable section
namespace Corner.BallZero
open Set Filter Topology Metric
open scoped Classical RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 400000
variable {k : ℕ} {x y : E k} {F G : E k → E k} {a b c t r ε : ℝ}

lemma UnitDegree.cont (h : UnitDegree F) : ContinuousOn F (disk k) := by
  obtain ⟨H,hc,h⟩ := h
  exact (hc.comp (continuousOn_const (c := (0:ℝ)) |>.prodMk continuousOn_id)
    (fun x hx => ⟨left_mem_Icc.mpr zero_le_one, hx⟩)).congr fun x hx => (h x hx).1.symm

lemma UnitDegree.step (hg : UnitDegree G) (hf : ContinuousOn F (disk k))
    (hn : ∀ x, ‖x‖ = 1 → ∀ t ∈ Icc (0:ℝ) 1, G x + t • (F x - G x) ≠ 0) :
    UnitDegree F := by
  have cg := hg.cont
  obtain ⟨H,hc,h⟩ := hg
  let t₁ (t : ℝ) := max 0 (2*t-1)
  let t₂ (t : ℝ) := max 0 (1-2*t)
  have mt₁ (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : t₁ t ∈ Icc (0:ℝ) 1 :=
    ⟨le_max_left .., max_le zero_le_one (by linarith [ht.2])⟩
  have mt₂ (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : t₂ t ∈ Icc (0:ℝ) 1 :=
    ⟨le_max_left .., max_le zero_le_one (by linarith [ht.1])⟩
  refine ⟨fun t x => H (t₁ t) x + t₂ t • (F x - G x), ?_, fun x hx => ⟨?_, ?_, ?_⟩⟩
  · have md : MapsTo Prod.snd (Icc (0:ℝ) 1 ×ˢ disk k) (disk k) := fun z hz => hz.2
    have c₁ : Continuous (fun z : ℝ × E k => t₁ z.1) := by unfold t₁; fun_prop
    have c₂ : Continuous (fun z : ℝ × E k => t₂ z.1) := by unfold t₂; fun_prop
    exact (hc.comp (s := Icc 0 1 ×ˢ disk k) ((c₁.prodMk continuous_snd).continuousOn)
        (fun z hz => ⟨mt₁ _ hz.1,hz.2⟩)).add
      (c₂.continuousOn.smul ((hf.sub cg).comp continuous_snd.continuousOn md))
  · norm_num [t₁,t₂,(h x hx).1]
  · norm_num [t₁,t₂,(h x hx).2.1]
  intro he t ht
  dsimp only
  rcases le_total (2*t) 1 with hl|hl
  · rw [show t₁ t = 0 from max_eq_left (sub_nonpos.mpr hl), (h x hx).1]
    exact hn x he _ (mt₂ _ ht)
  · rw [show t₂ t = 0 from max_eq_left (sub_nonpos.mpr hl), zero_smul, add_zero]
    exact (h x hx).2.2 he _ (mt₁ _ ht)

lemma UnitDegree.near (hg : UnitDegree G) (hf : ContinuousOn F (disk k))
    (hn : ∀ x, ‖x‖ = 1 → ‖F x - G x‖ < ‖G x‖) : UnitDegree F := by
  apply hg.step hf
  intro x hx t ht he
  have he' := congrArg norm (eq_neg_of_add_eq_zero_left he)
  rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at he'
  exact (hn x hx).not_ge (he'.le.trans (mul_le_of_le_one_left (norm_nonneg _) ht.2))

lemma identity (k : ℕ) : UnitDegree (id : E k → E k) := by
  refine ⟨fun _ x => x, continuous_snd.continuousOn, fun x _ => ⟨rfl,rfl,?_⟩⟩
  exact fun hx _ _ he => by simp [he] at hx

lemma outward (hc : ContinuousOn F (disk k))
    (h : ∀ x, ‖x‖ = 1 → 0 < ⟪F x,x⟫) : UnitDegree F := by
  apply (identity k).step hc
  intro x hx t ht he
  have H := congrArg (fun y => ⟪y,x⟫) he
  simp only [id,inner_add_left,real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq,
    hx, one_pow, inner_zero_left] at H
  rcases ht.1.eq_or_lt with rfl | hp
  · norm_num at H
  nlinarith [ht.2,h x hx]

end Corner.BallZero
