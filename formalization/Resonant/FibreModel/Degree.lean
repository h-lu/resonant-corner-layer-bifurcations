module
public import Resonant.FibreModel.Roots
public import Resonant.BlockDegree.Single
public import Resonant.BlockDegree.Strong
public import Resonant.BlockDegree.Exact

@[expose] public noncomputable section
set_option linter.concreteInstances false
variable [warp : Corner.FibreGauge.Warp]

-- Fibre-weighted version of Resonant.BlockDegree.Single
namespace Corner.BlockDegree
open Set Filter Topology Metric 
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 460000
open BallZero PacketParts
open CenterRank (single)
variable {k n m j r : ℕ} {x y : E k} {a b c h t ε K J T S : ℝ}
  {q : Fin r → ℕ} {D : ∀ l, E k →L[ℝ] E (q l)}
  {v : Normal} {M : Fin r → Cylinder} {A : Set ℝ}
  {e : Fin k → Packet r} {e₀ : ∀ l, Fin (q l) → Packet 1}
  {Φ : E k → ℝ} {F : ∀ l, E (q l) → ℝ} {l : Fin r}
open BandRank (box Models Minimum)
open Away (Regime)
variable {ι : Type} {R : Regime ι} {Y : Cylinder} {L₀ : Fin r → Levels} {ψ₀ : Fin r → Traveling}

structure AxialWorks (v : Normal) (Y : Cylinder) (h : ℝ) (A : Set ℝ)
    (e : Fin k → Packet 1) (Φ : E k → ℝ) (ε : ℝ) : Prop where
  basis : MFrame v (single Y) h A e
  field : Alive Φ (h^(9:ℝ))
  error : ∀ x : E k, ‖x‖ ≤ 1 → ∀ j : ℕ → ℝ, AxialModelCoefficients v (single Y) h e x j →
    |j 3| ≤ ε ∧ |j 4 - Φ x| ≤ ε

def AxialReady (v : Normal) (Y : Cylinder) (h : ℝ) (A : Set ℝ) (ε : ℝ) :=
  ∃ k, ∃ e : Fin k → Packet 1, ∃ Φ, AxialWorks v Y h A e Φ ε

lemma axial_quad (P : Packets.System v M h) (he : MFrame v M h A e)
    (ha : ∀ a ∈ A, ∀ u, MMode v M h a u → |a| ≤ ε)
    (hp : 0 ≤ ε) (hx : ‖x‖ ≤ 1) {j : ℕ → ℝ} (hj : AxialModelCoefficients v M h e x j) :
    |j 2| ≤ ε := by
  have hu := CenterBlocks.diagonal (c := 0) (a := ε) P he
    (fun a hb u hu => by rw [sub_zero]; exact ha a hb u hu) x
  rw [zero_mul,sub_zero] at hu
  rw [hj.2.2.1,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [mul_le_of_le_one_right hp (pow_le_one₀ (norm_nonneg _) hx (n:=2))]

lemma axial_fit (P : Packets.System v M h) (he : MFrame v M h A e) (hh : 0 < h)
    (ha : ∀ a ∈ A, ∀ u, MMode v M h a u → |a| ≤ ε) (hp : 0 ≤ ε)
    (hs : ∀ l, AxialReady v (M l) h A b)
    (hd : h^(10:ℝ) ≤ h^(9:ℝ) * (1 / (r+1:ℝ))^3) (hb : r*b ≤ ε) :
    StaticRoot.AxialFits v M h e 10 ε := by
  choose q e₀ F H using hs
  obtain ⟨D,G⟩ := PacketParts.split P he (fun l => (H l).basis)
  have hg := (product G (fun l => (H l).field) (Real.rpow_pos_of_pos hh _)).strong
  refine ⟨potential D F,⟨hg.toFourth,hg.degree,fun x hx => hd.trans (hg.lower x hx)⟩,
    fun x hx j hj => ⟨axial_quad P he ha hp hx hj,?_⟩⟩
  obtain ⟨Z,hZ,h₃,h₄⟩ := G.axial_coefficients hj
  have E l := (H l).error (D l x) ((bound G _ _).trans hx) _ (hZ l)
  have sum (f : Fin r → ℝ) (hf : ∀ l, |f l| ≤ b) : |∑ l, f l| ≤ ε := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact (Finset.sum_le_sum (fun l _ => hf l)).trans (by simpa using hb)
  rw [h₃,h₄,potential,← Finset.sum_sub_distrib]
  exact ⟨sum _ fun l => (E l).1,sum _ fun l => (E l).2⟩
end Corner.BlockDegree

-- Fibre-weighted version of Resonant.BlockDegree.Strong
namespace Corner.BlockDegree
open Set Filter Topology Metric 
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 460000
open BallZero PacketParts
open CenterRank (single)
variable {k n m j r : ℕ} {x y : E k} {a b c h t ε K J T S : ℝ}
  {q : Fin r → ℕ} {D : ∀ l, E k →L[ℝ] E (q l)}
  {v : Normal} {M : Fin r → Cylinder} {A : Set ℝ}
  {e : Fin k → Packet r} {e₀ : ∀ l, Fin (q l) → Packet 1}
  {Φ : E k → ℝ} {F : ∀ l, E (q l) → ℝ} {l : Fin r}
open BandRank (box Models Minimum)
open Away (Regime)
variable {ι : Type} {R : Regime ι} {Y : Cylinder} {L₀ : Fin r → Levels} {ψ₀ : Fin r → Traveling}

def AxialEnough (v : Normal) (Y : Cylinder) :=
  ∀ R : Regime ℝ, R.l.NeBot → SlowScale.Decides R → ∀ T, Narrow R v Y T →
    ∀ K : ℝ, ∀ᶠ i in R.l, AxialReady v Y (R.h i) (box (R.h i) T) (R.h i ^ K)

theorem axial_sufficient (H : Models v M L₀ ψ₀) (he : ∀ l, AxialEnough v (M l)) :
    BandRank.AxialSufficient v M := by
  intro R hn hd T k hm
  refine ⟨10,fun K => ?_⟩
  have hs : ∀ᶠ i in R.l, ∀ l, AxialReady v (M l) (R.h i) (box (R.h i) T) (R.h i ^ (K+1)) :=
    eventually_all.mpr fun l => he l R hn hd T (narrow H hm l) (K+1)
  filter_upwards [R.pos,H.all R,hm.flat K,hs,
    RankOne.shrink_bound R (lt_add_one K) (r:ℝ) zero_lt_one,
    RankOne.shrink_bound R (show (9:ℝ)<10 by norm_num) 1
      (show (0:ℝ) < (1/(r+1:ℝ))^3 by positivity)] with i hp hi ht hh hb ha e hf
  rw [one_mul,mul_comm] at ha
  rw [one_mul] at hb
  exact axial_fit hi.1.some hf hp (fun a hx u hu => ht a u hu (abs_le.mpr hx))
    (Real.rpow_nonneg hp.le _) hh ha.le hb.le
end Corner.BlockDegree

-- Fibre-weighted version of Resonant.BlockDegree.Exact
namespace Corner.BlockDegree
open Set Filter Topology Metric 
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 460000
open BallZero PacketParts
open CenterRank (single)
variable {k n m j r : ℕ} {x y : E k} {a b c h t ε K J T S : ℝ}
  {q : Fin r → ℕ} {D : ∀ l, E k →L[ℝ] E (q l)}
  {v : Normal} {M : Fin r → Cylinder} {A : Set ℝ}
  {e : Fin k → Packet r} {e₀ : ∀ l, Fin (q l) → Packet 1}
  {Φ : E k → ℝ} {F : ∀ l, E (q l) → ℝ} {l : Fin r}
open BandRank (box Models)
open Away (Regime)
variable {ι : Type} {R : Regime ι} {Y : Cylinder} {L₀ : Fin r → Levels} {ψ₀ : Fin r → Traveling}

lemma axial_of_lower {U : Fin k → Packet 1}
    (P : Packets.System v (single Y) h) (he : MFrame v (single Y) h A U)
    (hh : 0 < h) (hz : (0:ℝ) ∈ A) (hε : 0 ≤ ε)
    (h₃ : ∀ x : E k, ‖x‖ ≤ 1 → ∀ j, AxialModelCoefficients v (single Y) h U x j → |j 3| ≤ ε)
    (h₄ : ∀ x : E k, ‖x‖ = 1 → ∀ j, AxialModelCoefficients v (single Y) h U x j →
      h^(9:ℝ) ≤ 4*j 4) : AxialReady v Y h A ε := by
  have hn : Packets.CoversNull v (single Y) h A := fun _ _ => hz
  let G := PacketMaps.axial_terms P he hn 4
  refine ⟨k,U,diag G,he,positive (diag_fourth G) (Real.rpow_pos_of_pos hh _) (fun x hx =>
    h₄ x hx _ (PacketMaps.axial_coefficients P he hn x)),fun x hx j hj => ⟨h₃ _ hx _ hj,?_⟩⟩
  have hu : j 4 = diag G x :=
    PacketMaps.axial_agree P he hn hj (PacketMaps.axial_coefficients P he hn x) 4 le_rfl
  rwa [hu, sub_self,abs_zero]

lemma axial_empty (P : Packets.System v (single Y) h) (hh : 0 < h)
    (hz : (0:ℝ) ∈ A) (hε : 0 ≤ ε)
    (hn : ∀ a ∈ A, ∀ u, ¬ MMode v (single Y) h a u) : AxialReady v Y h A ε := by
  have hc : MCount v (single Y) h A 0 := by
    refine ⟨⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,?_⟩
    rintro n ⟨d,e,he,_⟩
    by_contra! h
    exact hn _ (he ⟨0,h⟩).1 _ (he ⟨0,h⟩).2
  obtain ⟨U,he,_⟩ := PacketFrame.basis P hc
  refine axial_of_lower P he hh hz hε (fun x _ j hj => ?_) (fun x hx => ?_)
  · rw [hj.2.2.2.1]
    simpa [packetSum,packetPair,bracket,cylInt] using hε
  have he : x = 0 := Subsingleton.elim _ _
  simp [he] at hx
end Corner.BlockDegree
