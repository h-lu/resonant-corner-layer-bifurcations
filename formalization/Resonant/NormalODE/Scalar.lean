module
public import Resonant.NormalODE.Surface

@[expose] public noncomputable section
namespace Corner.NormalODE
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {N i j k l : ℕ} {d : Data N} {y : E N} {g : Field N}
variable {O K : Set (E N × ℝ)} {F : E N × ℝ → Line} {v : Normal}
    {D : Set (E N)} {f : Bundle N} {m : ℤ} {a : TailSeries N} {s : ℝ}


def Homogeneous (d : Data N) := ∀ (c : ℝ) (g : Field N) (i) (x : E N),
  covNorm d (fun y => c*g y) i x = |c| * covNorm d g i x

lemma real_jet (f : Line) (a : ℝ) (w : Fin l → ℝ) :
    iteratedFDeriv ℝ l f a w = (∏ b, w b) * iteratedDeriv l f a := by
  simpa only [iteratedDeriv_eq_iteratedFDeriv,smul_eq_mul,mul_one] using
    (iteratedFDeriv ℝ l f a).map_smul_univ w (fun _ => 1)

lemma param_real (h : Homogeneous d) (F : E N × ℝ → Line) (z : E N × ℝ)
    (i j : ℕ) (s : ℝ) (w : Fin l → ℝ) :
    ParamMixed d F i j l z s w =
      |∏ b, w b| * Mixed d (fun y t => iteratedDeriv l (fun a => F (y,a) t) z.2) i j z.1 s := by
  unfold ParamMixed Mixed
  simp only [real_jet,iteratedDeriv_const_mul_field]
  exact h _ _ _ _

lemma product_small (w : Fin l → ℝ) (hw : ∀ a, ‖w a‖ ≤ 1) : |∏ b, w b| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀
    (fun b _ => abs_nonneg (w b)) (fun b _ => by simpa using hw b)

lemma mixed_nn (d : Data N) (f : Bundle N) (i j : ℕ) (y : E N) (s : ℝ) :
    0 ≤ Mixed d f i j y s := Real.sqrt_nonneg _

lemma param_real_le (h : Homogeneous d) (F : E N × ℝ → Line) (z : E N × ℝ)
    (i j : ℕ) (s : ℝ) (w : Fin l → ℝ) (hw : ∀ a, ‖w a‖ ≤ 1) :
    ParamMixed d F i j l z s w ≤
      Mixed d (fun y t => iteratedDeriv l (fun a => F (y,a) t) z.2) i j z.1 s := by
  rw [param_real h]
  exact mul_le_of_le_one_left (mixed_nn ..) (product_small w hw)

lemma bundle_to_local (h : Homogeneous d) {f : ℝ → Bundle N} (hf : BundleRapid d O f) :
    LocalSchwartz d O (fun z => f z.2 z.1) := by
  refine ⟨hf.1,fun K hk hc i j k l => ?_⟩
  obtain ⟨C,hC,hb⟩ := hf.2 K hk hc i j k l
  refine ⟨C,hC,fun z hz s w hw => ?_⟩
  exact (mul_le_mul_of_nonneg_left (param_real_le h _ _ _ _ _ w hw)
    (by positivity)).trans (hb z hz s)

lemma local_to_bundle (hf : LocalSchwartz d O F) :
    BundleRapid d O (fun a y => F (y,a)) := by
  refine ⟨hf.1,fun K hk hc i j k l => ?_⟩
  obtain ⟨C,hC,hb⟩ := hf.2 K hk hc i j k l
  refine ⟨C,hC,fun z hz s => ?_⟩
  simp only [iteratedDeriv_eq_iteratedFDeriv]
  exact hb z hz s (fun _ => 1) (fun _ => by simp)

def spread (f : Bundle N) (z : E N × ℝ) := f z.1

lemma param_spread (h : Homogeneous d) (f : Bundle N) (z : E N × ℝ)
    (i j : ℕ) (s : ℝ) (w : Fin l → ℝ) (hw : ∀ a, ‖w a‖ ≤ 1) :
    ParamMixed d (spread f) i j l z s w ≤ Mixed d f i j z.1 s := by
  refine (param_real_le h _ _ _ _ _ w hw).trans ?_
  by_cases he : l = 0
  · simp only [spread,iteratedDeriv_const,ite_eq_left he,le_refl]
  have hn : Mixed d (fun _ _ => 0) i j z.1 s = 0 := by
    unfold Mixed
    simpa [iteratedDeriv_const] using h 0 (fun _ => 0) i z.1
  simp only [spread,iteratedDeriv_const,ite_eq_right he,hn]
  exact mixed_nn ..


def spreadSeries (a : TailSeries N) : Series (E N × ℝ) := fun σ k z => a σ k z.1

lemma spread_smooth (hf : BundleSmooth d f) : LineSmooth d univ (spread f) :=
  fun z hz s => (hf _ hz.2 s).comp (f := fun p : (E N × ℝ) × ℝ => (p.1.1,p.2))
    (z,s) (contDiffAt_fst.fst.prodMk contDiffAt_snd)

lemma spread_rapid (h : Homogeneous d) (hf : BundleSmooth d f) (hr : Rapid d f) :
    LocalSchwartz d univ (spread f) := by
  refine ⟨spread_smooth hf,fun K hk _ i j k l => ?_⟩
  obtain ⟨C,hC,hb⟩ := hr i j k
  exact ⟨C,hC,fun z hz s w hw =>
    (mul_le_mul_of_nonneg_left (param_spread h f _ _ _ _ w hw)
      (by positivity)).trans (hb _ (hk hz).2 s)⟩

lemma spread_tails (h : Homogeneous d) (hf : BundleSmooth d f) (ha : HasTails d f m a) :
    ParamTails d univ (spread f) m (spreadSeries a) := by
  refine ⟨spread_smooth hf,fun σ hσ => ⟨fun k z hz =>
    ((ha σ hσ).1 k _ hz.2).comp (f := Prod.fst) z contDiffAt_fst,?_⟩⟩
  intro K hk _ r i j l
  obtain ⟨C,hC,hb⟩ := (ha σ hσ).2 r i j
  refine ⟨C,hC,fun z hz s hs w hw => ?_⟩
  exact (param_spread h (fun y t => f y t -
    ∑ k ∈ Finset.range r, a σ k y * |t|^(m-(k:ℤ))) z i j s w hw).trans
      (hb _ (hk hz).2 s hs)

def slice0 (F : E N × ℝ → Line) := fun y => F (y,0)

def at0 (a : Series (E N × ℝ)) : TailSeries N := fun σ k y => a σ k (y,0)

lemma slice_smooth (h : LineSmooth d univ F) : BundleSmooth d (slice0 F) :=
  fun y hy s => (h (y,0) ⟨mem_univ _,hy⟩ s).comp
    (f := fun p : E N × ℝ => ((p.1,0),p.2)) (y,s)
    ((contDiffAt_fst.prodMk contDiffAt_const).prodMk contDiffAt_snd)

lemma slice_rapid (hc : IsCompact d.surface) (h : LocalSchwartz d univ F) :
    Rapid d (slice0 F) := by
  intro i j k
  have hs : d.surface ×ˢ ({0} : Set ℝ) ⊆ overSurface d univ := fun _ hz => ⟨mem_univ _,hz.1⟩
  obtain ⟨C,hC,hb⟩ := h.2 _ hs (hc.prod isCompact_singleton) i j k 0
  refine ⟨C,hC,fun y hy s => ?_⟩
  simpa only [ParamMixed,iteratedFDeriv_zero_apply] using!
    hb (y,0) ⟨hy,rfl⟩ s Fin.elim0 (fun b => b.elim0)

lemma slice_tails (hc : IsCompact d.surface) {A : Series (E N × ℝ)}
    (h : ParamTails d univ F m A) : HasTails d (slice0 F) m (at0 A) := by
  intro σ hσ
  refine ⟨fun k y hy => ((h.2 σ hσ).1 k (y,0) ⟨mem_univ _,hy⟩).comp
    (f := fun x => (x,0)) y (contDiffAt_id.prodMk contDiffAt_const),?_⟩
  intro r i j
  have hs : d.surface ×ˢ ({0} : Set ℝ) ⊆ overSurface d univ := fun _ hz => ⟨mem_univ _,hz.1⟩
  obtain ⟨C,hC,hb⟩ := (h.2 σ hσ).2 _ hs (hc.prod isCompact_singleton) r i j 0
  refine ⟨C,hC,fun y hy s h' => ?_⟩
  simpa only [ParamMixed,iteratedFDeriv_zero_apply] using!
    hb (y,0) ⟨hy,rfl⟩ s h' Fin.elim0 (fun b => b.elim0)

end Corner.NormalODE
