# An alias rebound before any write through either name stays exact (the rolling-array shape).
def main():
    dp = [0, 1]
    for step in range(3):
        prev = dp
        dp = [prev[1], prev[0] + prev[1]]
        print(step, dp[0], dp[1], prev[0], prev[1])


if __name__ == "__main__":
    main()
