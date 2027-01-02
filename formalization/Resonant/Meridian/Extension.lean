module
public import Resonant.Meridian.Fredholm

@[expose] public noncomputable section
namespace Corner.Meridian
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g w u : Wave} {U V W : WaveJet} {M : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {i j k m n : ℕ} {p q : ℝ × ℝ}

variable {y y' w₀ : H}
variable {F G : Line} {d e : ℝ → ℂ} {l r : ℤ}
variable {L : Ladder}
variable {S : Scale} {A : Weight}
variable {u₀ u₁ : graph A} {v₀ v₁ : graph S.A}
variable {P : Problem S}


lemma continuous_ext (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    (hp : ∀ z, Function.Periodic (f z) period) (hq : ∀ z, Function.Periodic (g z) period)
    (he : WaveEqual f g) : f = g := by
  have hs : ∀ᵐ z, f z = g z := by
    filter_upwards [Measure.ae_ae_of_ae_prod he] with z hz
    have hk : EqOn (f z) (g z) (Ico 0 period) :=
      Measure.eqOn_Ico_of_ae_eq volume hz (hf.comp (continuous_const.prodMk continuous_id)).continuousOn
        (hg.comp (continuous_const.prodMk continuous_id)).continuousOn
    funext x
    obtain ⟨y,hy,heq⟩ := ((hp z).sub (hq z)).exists_mem_Ico₀ positive x
    exact sub_eq_zero.mp (heq.trans (sub_eq_zero.mpr (hk hy)))
  funext z x
  have ht : (fun t => f t x) = fun t => g t x :=
    Measure.eq_of_ae_eq (hs.mono fun _ h => congrFun h x) (hf.comp (continuous_id.prodMk continuous_const))
      (hg.comp (continuous_id.prodMk continuous_const))
  exact congrFun ht z

lemma rapid_ext (hf : rapidWave f) (hg : rapidWave g) (he : WaveEqual f g) : f = g :=
  continuous_ext hf.1.continuous hg.1.continuous hf.2.1 hg.2.1 he

lemma lift_ext (hf : rapidWave f) (hu : Rep (J S.A v₀) f) : v₀ = lift S hf :=
  J_injective S.L S.A hu.val

lemma lift_total (S : Scale) {v : graph S.A}
    (ho : ∀ f, ∀ hf : rapidWave f, ⟪lift S hf,v⟫_ℂ = 0) : v = 0 :=
  mode_total S (fun q => ho _ (test _ q))

lemma lift_test (S : Scale) {v w : graph S.A}
    (he : ∀ f, ∀ hf : rapidWave f, ⟪lift S hf,v⟫_ℂ = ⟪lift S hf,w⟫_ℂ) : v = w := by
  apply sub_eq_zero.mp
  apply lift_total S
  intro f hf
  rw [inner_sub_right,he f hf,sub_self]

lemma jet_ext (h : Represents u₀ U) (k : Represents u₁ V) (he : WaveEqual U.val V.val)
    (L : Ladder) : u₀ = u₁ := J_injective L _ ((h.val.congr he).eq k.val)

def Regular (P : Problem S) := ∀ (a : ℝ) (u : graph S.A) (f : Wave), rapidWave f →
  P.T u = (a:ℂ) • dual S (J S.A u) + dual S (rep f) → ∃ g, rapidWave g ∧ Rep (J S.A u) g

lemma Regular.eigen (hr : Regular P) (he : P.Eigen a v₀) :
    ∃ g, rapidWave g ∧ Rep (J S.A v₀) g := by
  apply hr a v₀ 0 zero_rapid
  rw [← Rep.zero.val,map_zero,add_zero]
  exact he

lemma Regular.solve (hr : Regular P) (hf : rapidWave f) (he : P.T v₀ = dual S (rep f)) :
    ∃ g, rapidWave g ∧ Rep (J S.A v₀) g := by
  apply hr 0 v₀ f hf
  rwa [Complex.ofReal_zero,zero_smul,zero_add]

structure Realization (v : Normal) (M : Cylinder) (h : ℝ) (m : ℕ) where
  scale : Scale
  prob : Problem scale
  form : ∀ {u w : graph scale.A} {U W : WaveJet}, Represents u U → Represents w W →
    (period:ℂ)*jetForm v M h m U W = ⟪u,prob.T w⟫_ℂ


end Corner.Meridian
